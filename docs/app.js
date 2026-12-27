(() => {
'use strict';

const TAU = Math.PI * 2;
const LOG2 = Math.log10(2);
const LOG3 = Math.log10(3);
const RGB = {
  ink: '7,11,20', chart: '14,21,37', ivory: '240,236,226', silver: '155,176,204',
  brass: '223,177,91', cerulean: '88,166,255', emerald: '56,211,153', rose: '240,100,120'
};
const rgba = (name, a) => `rgba(${RGB[name]},${a < 0 ? 0 : a > 1 ? 1 : a})`;
const TONE = { zero: 'emerald', class: 'cerulean', rose: 'rose' };
const SERIF = '"Source Serif 4", Georgia, serif';
const DISPLAY = '"Playfair Display", Georgia, serif';
const MONO = '"JetBrains Mono", ui-monospace, monospace';
const REPO = 'https://github.com/TheLarkInn/klein-hypersurfaces-conjecture1-v2';

const $ = (sel, root = document) => root.querySelector(sel);
const $$ = (sel, root = document) => [...root.querySelectorAll(sel)];
const clamp = (v, lo, hi) => Math.min(hi, Math.max(lo, v));
const lerp = (a, b, t) => a + (b - a) * t;
const smooth = (a, b, v) => { const t = clamp((v - a) / (b - a), 0, 1); return t * t * (3 - 2 * t); };
const fmt = n => n.toString().replace(/\B(?=(\d{3})+(?!\d))/g, ',');
const calmQuery = matchMedia('(prefers-reduced-motion: reduce)');
const calm = () => calmQuery.matches;
const ease = (cur, to, rate, dt) => calm() ? to : cur + (to - cur) * (1 - Math.exp(-rate * dt));

/* ---------- canvas stages: one loop, drawn only while on screen ---------- */

const stages = [];
let raf = 0, last = 0;

function stage(canvas, draw) {
  const ctx = canvas.getContext('2d');
  const s = { canvas, ctx, w: 0, h: 0, dpr: 1, seen: false, dirty: true, draw, poke() { s.dirty = true; wake(); } };
  new ResizeObserver(() => {
    const w = canvas.clientWidth, h = canvas.clientHeight;
    s.dpr = Math.min(window.devicePixelRatio || 1, 2);
    s.w = w; s.h = h;
    canvas.width = Math.round(w * s.dpr);
    canvas.height = Math.round(h * s.dpr);
    s.poke();
  }).observe(canvas);
  new IntersectionObserver(([entry]) => { s.seen = entry.isIntersecting; if (s.seen) s.poke(); }, { rootMargin: '60px' }).observe(canvas);
  stages.push(s);
  return s;
}

function wake() {
  if (!raf && !document.hidden) { last = performance.now(); raf = requestAnimationFrame(tick); }
}

function tick(now) {
  raf = 0;
  const dt = Math.min(.05, Math.max(0, (now - last) / 1000));
  last = now;
  let live = false;
  for (const s of stages) {
    if (!s.seen || !s.w || (calm() && !s.dirty)) continue;
    s.dirty = false;
    s.ctx.setTransform(s.dpr, 0, 0, s.dpr, 0, 0);
    s.ctx.clearRect(0, 0, s.w, s.h);
    s.draw(s, calm() ? 0 : dt, now / 1000);
    if (!calm()) live = true;
  }
  if (live && !document.hidden) raf = requestAnimationFrame(tick);
}

document.addEventListener('visibilitychange', wake);
calmQuery.addEventListener('change', () => stages.forEach(s => s.poke()));

/* ---------- small maths typesetter for canvas labels: $x_{0}^{m-1}$ ---------- */

const layouts = new Map();

function layout(ctx, str, size, weight, face) {
  const key = `${str}|${size}|${weight}|${face}`;
  const hit = layouts.get(key);
  if (hit) return hit;
  const runs = [];
  let x = 0, math = false, i = 0;
  const put = (text, sz, dy, italic, at) => {
    const font = `${italic ? 'italic ' : ''}${weight} ${sz.toFixed(1)}px ${face}`;
    ctx.font = font;
    runs.push({ text, font, x: at, dy });
    return ctx.measureText(text).width;
  };
  while (i < str.length) {
    if (str[i] === '$') { math = !math; i++; continue; }
    if (math && (str[i] === '_' || str[i] === '^')) {
      const start = x;
      let widest = 0;
      while (str[i] === '_' || str[i] === '^') {
        const down = str[i++] === '_';
        let group;
        if (str[i] === '{') { const j = str.indexOf('}', i); group = str.slice(i + 1, j); i = j + 1; } else group = str[i++];
        widest = Math.max(widest, put(group, size * .68, down ? size * .24 : -size * .4, /^[a-zξα]+$/i.test(group), start));
      }
      x = start + widest + size * .05;
      continue;
    }
    let j = i + 1;
    if (math) {
      const letter = c => /[a-zξα]/i.test(c);
      const kind = letter(str[i]);
      while (j < str.length && !'$_^'.includes(str[j]) && letter(str[j]) === kind) j++;
      x += put(str.slice(i, j), size, 0, kind, x);
    } else {
      while (j < str.length && str[j] !== '$') j++;
      x += put(str.slice(i, j), size, 0, false, x);
    }
    i = j;
  }
  const out = { runs, width: x };
  layouts.set(key, out);
  return out;
}

function text(ctx, str, x, y, { size = 15, color = rgba('ivory', 1), align = 'left', weight = 400, face = SERIF, halo = '' } = {}) {
  const l = layout(ctx, str, size, weight, face);
  const x0 = align === 'center' ? x - l.width / 2 : align === 'right' ? x - l.width : x;
  ctx.textAlign = 'left';
  ctx.textBaseline = 'alphabetic';
  if (halo) {
    ctx.strokeStyle = halo; ctx.lineWidth = 6; ctx.lineJoin = 'round';
    for (const r of l.runs) { ctx.font = r.font; ctx.strokeText(r.text, x0 + r.x, y + r.dy); }
  }
  ctx.fillStyle = color;
  for (const r of l.runs) { ctx.font = r.font; ctx.fillText(r.text, x0 + r.x, y + r.dy); }
  return l.width;
}

document.fonts?.ready.then(() => { layouts.clear(); stages.forEach(s => s.poke()); });

function dot(ctx, x, y, r, tone, a = 1) {
  ctx.fillStyle = rgba(tone, a * .16);
  ctx.beginPath(); ctx.arc(x, y, r * 3, 0, TAU); ctx.fill();
  ctx.fillStyle = rgba(tone, a);
  ctx.beginPath(); ctx.arc(x, y, r, 0, TAU); ctx.fill();
}

function noise(seed) {
  let s = seed >>> 0;
  return () => { s = (s + 0x6D2B79F5) >>> 0; let t = s; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
}

const skyRand = noise(20012);
const SKY = Array.from({ length: 220 }, () => [skyRand(), skyRand(), skyRand() ** 4]);
function sky(ctx, w, h, a = 1) {
  for (const [x, y, m] of SKY) {
    ctx.fillStyle = rgba('silver', a * (.1 + m * .5));
    const r = .5 + m * .9;
    ctx.fillRect(x * w - r / 2, y * h - r / 2, r, r);
  }
}

/* ---------- data, from the manuscript's Table 1, Theorem 1.1 and Corollary 1.3 ---------- */

const MODULES = [
  ['The master cutoff lemma; closures in <i>n</i> = 8; the equality with ξ<sub>68</sub> in <i>n</i> = 6'],
  ['Pigeonhole and quotient-order bounds; the conic bundle on <i>X</i><sub>110</sub>'],
  ['Theorem 3.3+; candidate primes of <i>n</i> = 10; the universal Mersenne identity'],
  ['Closures in <i>n</i> = 10; the complete case <i>n</i> = 12'],
  ['Orbit theorems for <i>p</i> = 2 and odd <i>p</i>; <i>n</i> = 24'],
  ['Parity coupling for <i>N</i> = 2<i>p</i>; <i>n</i> = 32, 36'],
  ['Global exponent synchronization; <i>n</i> = 20'],
  ['Theorem 3.3+ for every exponent; <i>n</i> = 14, 16'],
  ['Multi-prime elimination; <i>n</i> = 18, 22'],
  ['Rationality of two-block quotients; <i>n</i> = 26, 30'],
  ['Synchronized elimination; <i>n</i> = 28, 34'],
  ['The 4<i>M</i> pair-lift; <i>n</i> = 38 to 44, 56, 60, 62'],
  ['Orbit classification for <i>N</i> = 2<i>p</i>; <i>n</i> = 48, 50, 72, 80, 84'],
  ['Fibre-exact closures; <i>n</i> = 46, 92, 104, 126'],
  ['Even-multiplicity annihilation; <i>n</i> = 54, 116, 120'],
  ['Zero-factoring lemmas for <i>p</i> ≡ 1 (mod 15); <i>n</i> = 52, and to <i>n</i> = 1,260'],
  ['The master theorem for every <i>p</i> ≥ 11; candidate primes of <i>n</i> = 58; <i>n</i> = 10,016'],
  ['The family <i>N</i> = 2<i>p<sup>m</sup></i>; <i>n</i> = 74, 96, 720, 1,920'],
  ['All 4,551 closures of order 60 in <i>n</i> = 58; the family <i>N</i> = 4<i>p<sup>m</sup></i>; <i>n</i> = 20,012']
].map(([what], i) => [i + 1, what]);
const moduleLink = i => `<a href="${REPO}/tree/main/lean">Module ${i}</a>`;

/* n, candidate primes, rejected, |E^n(K)|, status, open denominators, modules, certificate, note */
const DIMS = [
  [2, 0, 0, 4, 'zero', [], [], '', 'A surface, so Lefschetz (1,1) settles the Hodge statement. The enumeration gives {20, 30, 60, 120}.'],
  [4, 34, 25, 11, 'zero', [], [1, 2], 'cert_klein_conjecture1_all_27_prime_power_cutoffs', 'The exact set, together with Corollary 0.5 of Pastrana and Villaflor, closes all 11 denominators.'],
  [6, 35, 27, 8, 'rose', ['204 = ξ₆₈'], [1, 2], 'cert_klein_n6_e204_exact_equality_xi68', 'Conjecture 1 is settled here. At <i>e</i> = 204 the Klein character equals ξ<sub>68</sub> exactly, for <i>m</i> ≡ 20, 44, 128, 152 (mod 204). That class has degree 68, beyond the range where Fermat classes are known to be algebraic, so the dimension is excluded. It is an open problem, and no counterexample is claimed.'],
  [8, 43, 33, 13, 'zero', [], [1, 2, 3], 'cert_klein_n8_e220_13term_kubert_reduction_to_xi55', '<i>e</i> = 2,046 closes by the Mersenne identity. <i>e</i> = 220 reduces in 13 terms to 2ξ<sub>55</sub>, with no ξ<sub>44</sub> part.'],
  [10, 192, 172, 38, 'zero', [], [3, 4], 'cert_klein_n10_all_11_remaining_q_ge_65_in_DS', 'Theorem 3.3+ cuts the search from 3.60 × 10<sup>13</sup> pairs to 2,902,488. All 38 denominators close; <i>e</i> = 195 reduces to 5ξ<sub>39</sub>.'],
  [12, 21, 12, 7, 'zero', [], [4], 'cert_klein_n12_all_7_denominators_pure_kubert', 'All 7 denominators close by Kubert relations alone, with no input from Fermat torsion classes.'],
  [14, 33, 24, 19, 'class', ['255'], [8, 14], 'cert_n46_all_27_z_ord1_torsion_decomp_and_n14_honest_audit', '18 of 19 close. At <i>e</i> = 255 the fibre-exact condition fails, and the class reduces to 17ξ<sub>15</sub> + 5ξ<sub>51</sub> + 3ξ<sub>85</sub>.'],
  [16, 51, 40, 46, 'class', ['285'], [8], 'cert_klein_n16_e285_exact_reduction_to_3_xi95', '45 of 46 close, up to 524,286. The last, <i>e</i> = 285, reduces to 3ξ<sub>95</sub>.'],
  [18, 39, 26, 59, 'class', ['492'], [9], 'cert_klein_n18_58_of_59_closed_and_e492_to_3xi164', '58 of 59 close, up to 2,097,150. The last, <i>e</i> = 492, reduces to 3ξ<sub>164</sub>.'],
  [20, 68, 54, 22, 'zero', [], [7], 'cert_klein_n20_e253_and_e506_1term_p23_kubert', 'All 22 close across 240 admissible residues. <i>e</i> = 253 and 506 close by one-term identities at the prime 23.'],
  [22, 61, 45, 110, 'class', ['204', '476', '612'], [9], 'cert_klein_n22_107_of_110_closed_and_xi68_trinity', '107 of 110 close. The other three are 3, 7 and 9 times 68, and each reduces to that multiple of ξ<sub>68</sub>.'],
  [24, 27, 16, 7, 'zero', [], [5], 'cert_klein_n24_all_7_denominators_closed_to_134M', 'All 7 close, up to 134,217,726.'],
  [26, 47, 31, 68, 'class', ['696'], [10], 'cert_klein_n26_67_of_68_closed_to_536M_and_e696_decomposition', '67 of 68 close. The last, <i>e</i> = 696, reduces to 29ξ<sub>24</sub> + 8ξ<sub>87</sub> + 6ξ<sub>116</sub>.'],
  [28, 67, 49, 153, 'class', ['465', '744'], [10, 11], 'cert_klein_n28_151_of_153_closed_to_2B_and_torsion_decomp', '151 of 153 close. Two remain, reducing to 3ξ<sub>155</sub> and 6ξ<sub>124</sub>.'],
  [30, 37, 24, 34, 'zero', [], [10], 'cert_klein_n30_all_34_denominators_closed_to_8B_zero_exceptions', 'All 34 close, up to 8,589,934,590.'],
  [32, 32, 20, 11, 'zero', [], [6], 'cert_klein_n32_all_11_denominators_closed_to_34B', 'All 11 close, up to 34,359,738,366.'],
  [34, 112, 93, 546, 'class', ['555', '1938'], [10, 11], 'cert_klein_n34_remaining_closures_and_open_e555', '544 of 546 close. Two remain, reducing to 5ξ<sub>111</sub> and 6ξ<sub>323</sub>.'],
  [36, 34, 23, 11, 'zero', [], [6], 'cert_klein_n36_all_11_denominators_closed_to_549B', 'All 11 close, up to 549,755,813,886.'],
  [38, 70, 54, 208, 'class', ['204', '748'], [12], 'cert_klein_n38_n40_n42_contiguous_to_44_and_185_primes', '206 of 208 close. The two that remain both reduce to ξ<sub>68</sub>.'],
  [40, 59, 40, 184, 'class', ['609'], [12], 'cert_klein_n38_n40_n42_contiguous_to_44_and_185_primes', '183 of 184 close. The last, <i>e</i> = 609, reduces to 3ξ<sub>203</sub>.'],
  [42, 56, 35, 137, 'class', ['920'], [12], 'cert_klein_n38_n40_n42_contiguous_to_44_and_185_primes', '136 of 137 close. The last, <i>e</i> = 920, reduces to 10ξ<sub>92</sub>.'],
  [44, 32, 18, 22, 'zero', [], [12], 'cert_klein_n44_n56_n60_10_of_10_2p_zero_exceptions_to_9Q', 'All 22 close, up to 140.7 trillion.'],
  [46, 105, 82, 791, 'class', ['255', '595', '765', '2652'], [13, 14], 'cert_klein_n46_univ_master_4M_sealing_25_of_25_n_le_50', '787 of 791 close. Four remain, reducing to ξ<sub>85</sub>, ξ<sub>119</sub> and ξ<sub>221</sub>.'],
  [48, 39, 22, 146, 'zero', [], [13], 'cert_klein_n48_all_146_closed_19th_zero_exception_dim', 'All 146 close, including an 86-term certificate at <i>e</i> = 2,510.'],
  [50, 58, 39, 124, 'class', ['1272'], [13], 'cert_klein_n50_123_of_124_closed_to_9Q_and_58_primes', '123 of 124 close. The last, <i>e</i> = 1,272, reduces to 53ξ<sub>24</sub> + 8ξ<sub>159</sub> + 6ξ<sub>212</sub>.'],
  [52, 49, 31, 223, 'class', ['285', '1308'], [16], 'cert_klein_n52_all_z_ord1_and_exact_torsion_decomp', '221 of 223 close. Two remain, reducing to 3ξ<sub>95</sub> and 4ξ<sub>327</sub>.'],
  [54, 53, 34, 258, 'class', ['204'], [15], 'cert_n54_z_ord1_e60_e120_e348_e696_and_sole_open_e204_to_3xi68', '257 of 258 close. The last, <i>e</i> = 204, reduces to ξ<sub>68</sub>.'],
  [56, 38, 23, 80, 'zero', [], [12], 'cert_klein_n44_n56_n60_10_of_10_2p_zero_exceptions_to_9Q', 'All 80 close, up to 576.5 quadrillion.'],
  [58, 235, 202, 4551, 'class', ['492'], [17, 19], 'cert_n58_all_4551_d60_closed_over_Z_sealing_unbroken_31_of_31_n2_to_62', 'All 4,551 denominators of exact order 60 close over ℤ, up to 2.3058 × 10<sup>18</sup>: 4,433 by the <i>p</i> = 2 orbit theorem, 95 by the master prime theorem, 23 by explicit certificates. For proper divisors of 60 the problem reduces to smaller dimensions, and <i>e</i> = 492 remains open from <i>n</i> = 18.'],
  [60, 28, 17, 19, 'zero', [], [12], 'cert_klein_n44_n56_n60_10_of_10_2p_zero_exceptions_to_9Q', 'All 19 close, up to 9.22 quintillion.'],
  [62, 45, 29, 127, 'zero', [], [12], 'cert_klein_n62_all_127_denominators_closed_to_36Q_zero_exceptions', 'Here <i>N</i> = 2<sup>6</sup>. All 127 close, up to 36,893,488,147,419,103,230.']
].map(([n, primes, rejected, size, status, open, modules, cert, note]) => ({ n, N: n + 2, primes, rejected, size, status, open, modules, cert, note }));

const BATCHES = [
  [16, [211, 421, 541, 571, 631]],
  [17, [109, 167, 223, 227, 229, 317, 337, 353, 379, 383, 457, 521, 523, 547, 587, 613, 643, 647, 691, 701, 733, 757, 811, 823, 827, 829, 839, 859, 877, 881, 983, 991, 1009, 1021, 1051, 1069, 1097, 1109, 1153, 1163]],
  [17, [1181, 1213, 1237, 1249, 1259, 1277, 1291, 1301, 1303, 1319, 1373, 1399, 1447, 1459, 1471, 1483, 1493, 1523, 1609, 1637, 1657, 1669, 1699, 1709, 1723, 1741, 1747, 1759, 1801, 1867, 1913, 1933, 1949, 1951, 1997, 1999, 2011, 2053, 2083]],
  [17, [5009]],
  [18, [2087, 2089, 2113, 2131, 2179, 2213, 2237, 2239, 2243, 2251, 2267, 2269, 2297, 2309, 2311, 2341, 2371, 2441, 2467, 2473]],
  [18, [2477, 2503, 2521, 2539, 2557, 2591, 2617, 2633, 2657, 2659, 2671, 2689, 2707, 2731, 2749, 2777, 2789, 2797, 2843, 2857]],
  [19, [2879, 2917, 3001, 3011, 3019, 3079, 3083, 3089, 3167, 3169, 3187, 3191, 3217, 3221, 3253, 3271, 3301, 3313, 3323, 3331, 3343, 3361, 3371, 3373, 3463, 3517, 3529, 3557, 3559, 3607, 3613, 3659, 3697, 3727, 3733, 3823, 3833, 3847, 3877, 3889, 3919, 3929, 3931, 3947, 3967, 3989, 4021, 4027, 4051, 4093]],
  [19, [10007]]
];
const FAMILY_2P = BATCHES.flatMap(([mod, ps]) => ps.map(p => ({ p, N: 2 * p, n: 2 * p - 2, mod }))).sort((a, b) => a.p - b.p);
const LARGE_ENUMERATED = [72, 74, 80, 84, 92, 96, 104, 116, 120, 126];
const FAMILY_2PM = [[7, 1, 4], [7, 2, 18], [19, 1, 6], [19, 2, 18], [31, 1, 12], [31, 2, 18]].map(([p, m, mod]) => ({ p, m, N: 2 * p ** m, n: 2 * p ** m - 2, mod }));
const FAMILY_4PM = [19, 353, 647, 1163, 1301, 1493].map(p => ({ p, N: 4 * p, n: 4 * p - 2, mod: p === 19 ? 18 : 19 }));

const sizeOf = n => (n + 3) * LOG2;
const mersenne = N => 2n * ((1n << BigInt(N)) - 1n);

/* ---------- 1. hero: Klein ring below, character ring above ---------- */

(() => {
  const canvas = $('#astrolabe');
  const slider = $('#dim'), line = $('#dim-line'), ticks = $('#dim-ticks');
  const CHOICES = [4, 8, 10, 12, 20, 36, 58, 62];
  const MAX = 64;
  const ring = new Float64Array(MAX), ringTo = new Float64Array(MAX);
  const show = new Float64Array(MAX), showTo = new Float64Array(MAX);
  const top = new Float64Array(MAX), topTo = new Float64Array(MAX);
  const st = { n: 20, N: 22, e: 1n, powers: [], units: [], unit: 0, clock: 0, tone: 'emerald', yaw: .35, spin: 0, pitch: .5, pitchTo: .5, runner: 0, zoom: .9 };

  const gcd = (a, b) => { while (b) [a, b] = [b, a % b]; return a; };

  function rotate() {
    const t = st.units[st.unit], { e, N } = st;
    let sum = 0n;
    for (let k = 0; k < N; k++) {
      const v = (t * st.powers[k]) % e;
      sum += v;
      const target = TAU * Number((v << 40n) / e) / 2 ** 40;
      const d = (((target - top[k]) % TAU) + TAU * 1.5) % TAU - Math.PI;
      topTo[k] = top[k] + d;
    }
    const balanced = 2n * sum === BigInt(N) * e;
    line.innerHTML = `<b>N = ${N}</b> coordinates in one ring. At <b>e = ${fmt(e)}</b> the character’s ${N} residues sum to ${balanced ? `exactly <b>${N / 2} · e</b>` : 'an unbalanced total'}, whichever unit <i>t</i> turns it. Now <b>t = ${fmt(t)}</b>.`;
  }

  function choose(n) {
    const N = n + 2, e = mersenne(N), m = 1n << BigInt(N - 1);
    const r = (((1n - m) % e) + e) % e;
    st.n = n; st.N = N; st.e = e;
    st.powers = [1n];
    for (let k = 1; k < N; k++) st.powers.push((st.powers[k - 1] * r) % e);
    st.units = [];
    for (let j = 1; st.units.length < 24; j++) {
      let t = (e * BigInt(Math.round((j * .6180339887 % 1) * 1e6))) / 1000000n | 1n;
      while (gcd(t, e) !== 1n) t += 2n;
      st.units.push(t % e);
    }
    st.unit = 0; st.clock = 0;
    st.tone = n === 58 ? 'cerulean' : 'emerald';
    for (let k = 0; k < MAX; k++) {
      ringTo[k] = k < N ? TAU * k / N : TAU;
      showTo[k] = k < N ? 1 : 0;
    }
    rotate();
    slider.setAttribute('aria-valuetext', `n = ${n}, ${N} coordinates`);
    $$('button', ticks).forEach((b, i) => b.classList.toggle('on', CHOICES[i] === n));
    hero.poke();
  }

  CHOICES.forEach((n, i) => {
    const b = document.createElement('button');
    b.type = 'button'; b.tabIndex = -1; b.textContent = n;
    b.addEventListener('click', () => { slider.value = i; choose(n); });
    ticks.append(b);
  });
  slider.addEventListener('input', () => choose(CHOICES[+slider.value]));

  let drag = null;
  canvas.addEventListener('pointerdown', ev => { drag = { x: ev.clientX, y: ev.clientY, yaw: st.yaw, pitch: st.pitchTo }; canvas.setPointerCapture(ev.pointerId); });
  canvas.addEventListener('pointermove', ev => {
    if (!drag) return;
    st.yaw = drag.yaw + (ev.clientX - drag.x) * .006;
    st.pitchTo = clamp(drag.pitch + (ev.clientY - drag.y) * .004, .16, 1.25);
    hero.poke();
  });
  const release = () => { drag = null; };
  canvas.addEventListener('pointerup', release);
  canvas.addEventListener('pointercancel', release);

  /* almucantars: circles of equal altitude under stereographic projection, latitude 41 degrees */
  const LAT = 41 * Math.PI / 180;
  const ALMUCANTARS = Array.from({ length: 9 }, (_, i) => {
    const alt = i * 10 * Math.PI / 180, d = Math.sin(LAT) + Math.sin(alt);
    return [Math.cos(LAT) / d, Math.cos(alt) / d];
  });

  const BUCKETS = 4;
  const lists = new Map();
  const seg = (style, x1, y1, x2, y2, depth) => {
    const b = clamp(Math.floor((depth + 1.35) / 2.7 * BUCKETS), 0, BUCKETS - 1);
    const key = style * BUCKETS + b;
    let l = lists.get(key);
    if (!l) lists.set(key, l = []);
    l.push(x1, y1, x2, y2);
  };
  const STYLES = [
    ['brass', .8, .3],      // 0 engraved plate
    ['brass', 1.1, .75],    // 1 limb
    ['brass', 2, 1],        // 2 polygon
    ['brass', 8, .11],      // 3 polygon halo
    ['silver', .7, .34],    // 4 outer rings
    ['brass', .8, .42],     // 5 character chords
    ['brass', 1.5, .95]     // 6 alidade
  ];

  const hero = stage(canvas, (s, dt, now) => {
    const { ctx, w, h } = s;
    const wide = w > 860;
    st.clock += dt;
    if (st.clock > 5.2) { st.clock = 0; st.unit = (st.unit + 1) % st.units.length; rotate(); }
    if (!drag) st.yaw += dt * .075;
    st.spin -= dt * .045;
    st.pitch = ease(st.pitch, st.pitchTo, 7, dt);
    st.runner = (st.runner + dt * Math.min(st.N * .11, 3.4)) % st.N;
    st.zoom = ease(st.zoom, 1, 1.6, dt);
    for (let k = 0; k < MAX; k++) {
      ring[k] = ease(ring[k], ringTo[k], 4.2, dt);
      show[k] = ease(show[k], showTo[k], 5, dt);
      top[k] = ease(top[k], topTo[k], 2.6, dt);
    }

    const cx = wide ? w * .69 : w * .5;
    const cy = wide ? h * .4 : h * .5;
    const R = (wide ? Math.min(h * .335, w * .225) : Math.min(w * .335, h * .36)) * st.zoom;
    const cyw = Math.cos(st.yaw), syw = Math.sin(st.yaw), cp = Math.cos(st.pitch), sp = Math.sin(st.pitch);
    const LOW = -.5, HIGH = .58, RT = .84;
    let X = 0, Y = 0, D = 0;
    const at = (x, y, z) => {
      const x1 = x * cyw - z * syw, z1 = x * syw + z * cyw;
      D = y * sp + z1 * cp;
      const f = 4.6 / (4.6 - D);
      X = cx + x1 * f * R;
      Y = cy + (z1 * sp - y * cp) * f * R;
    };
    const flat = (a, r, y) => at(Math.cos(a) * r, y, Math.sin(a) * r);

    sky(ctx, w, h, .8);

    const circle = (style, r, y, steps, ox = 0, oz = 0, clip = 0) => {
      let px = 0, py = 0, ok = false;
      for (let i = 0; i <= steps; i++) {
        const a = TAU * i / steps, x = ox + Math.cos(a) * r, z = oz + Math.sin(a) * r;
        const inside = !clip || x * x + z * z <= clip * clip;
        if (inside) { at(x, y, z); if (ok) seg(style, px, py, X, Y, D); px = X; py = Y; }
        ok = inside;
      }
    };
    const tilted = (style, r, tilt, phase, steps, tick) => {
      const ct = Math.cos(tilt), s2 = Math.sin(tilt);
      let px = 0, py = 0;
      for (let i = 0; i <= steps; i++) {
        const a = TAU * i / steps + phase, x = Math.cos(a) * r, z = Math.sin(a) * r;
        at(x, z * s2, z * ct);
        if (i) seg(style, px, py, X, Y, D);
        px = X; py = Y;
        if (tick && i % tick === 0) {
          const q = i % (tick * 6) === 0 ? 1.055 : 1.026;
          at(x * q, z * s2 * q, z * ct * q);
          seg(style, px, py, X, Y, D);
        }
      }
    };

    for (const [oz, r] of ALMUCANTARS) circle(0, r * .9, LOW, 72, 0, -oz * .9 + .12, .985);
    circle(1, 1.16, LOW, 120); circle(1, 1.31, LOW, 120); circle(0, 1.205, LOW, 120);
    for (let i = 0; i < 180; i++) {
      const a = TAU * i / 180, big = i % 15 === 0;
      flat(a, big ? 1.16 : 1.205, LOW); const x = X, y = Y, d = D;
      flat(a, i % 5 === 0 ? 1.31 : 1.26, LOW);
      seg(big ? 1 : 0, x, y, X, Y, d);
    }
    circle(1, RT, HIGH, 120); circle(0, RT + .055, HIGH, 120);
    for (let i = 0; i < 120; i++) {
      const a = TAU * i / 120;
      flat(a, RT, HIGH); const x = X, y = Y, d = D;
      flat(a, RT + (i % 10 === 0 ? .055 : .028), HIGH);
      seg(i % 10 === 0 ? 1 : 0, x, y, X, Y, d);
    }
    tilted(4, 1.62, 23.44 * Math.PI / 180, st.spin, 144, 2);
    tilted(4, 1.5, -1.12, -st.spin * .7, 144, 4);

    const bx = [], by = [], bd = [], tx = [], ty = [], td = [];
    for (let k = 0; k < MAX; k++) {
      if (show[k] < .01) continue;
      flat(ring[k], 1, LOW); bx[k] = X; by[k] = Y; bd[k] = D;
      flat(top[k], RT, HIGH); tx[k] = X; ty[k] = Y; td[k] = D;
    }
    const drawn = bx.length;
    for (let k = 0; k < drawn; k++) {
      const j = k + 1 < drawn ? k + 1 : 0;
      const d = (bd[k] + bd[j]) / 2;
      seg(3, bx[k], by[k], bx[j], by[j], d);
      seg(2, bx[k], by[k], bx[j], by[j], d);
      if (k + 1 < drawn && show[k + 1] > .5) seg(5, tx[k], ty[k], tx[j], ty[j], (td[k] + td[j]) / 2);
    }
    const head = Math.floor(st.runner), nose = st.runner - head;
    const ringAngle = u => { const k = Math.floor(u) % st.N, f = u - Math.floor(u); return [k, f]; };
    {
      const a = TAU * st.runner / st.N;
      flat(a, 1.31, LOW); const x = X, y = Y, d = D;
      flat(a + Math.PI, 1.31, LOW);
      seg(6, x, y, X, Y, d);
    }

    ctx.lineCap = 'round';
    ctx.globalCompositeOperation = 'lighter';
    const flush = (from, to) => {
      for (let b = from; b < to; b++) {
        for (let si = 0; si < STYLES.length; si++) {
          const l = lists.get(si * BUCKETS + b);
          if (!l || !l.length) continue;
          const [tone, width, alpha] = STYLES[si];
          ctx.strokeStyle = rgba(tone, alpha * (.3 + .7 * (b + 1) / BUCKETS));
          ctx.lineWidth = width;
          ctx.beginPath();
          for (let i = 0; i < l.length; i += 4) { ctx.moveTo(l[i], l[i + 1]); ctx.lineTo(l[i + 2], l[i + 3]); }
          ctx.stroke();
          l.length = 0;
        }
      }
    };
    flush(0, BUCKETS);

    /* threads: vertex k of Y to residue t·r^k on the ring of X */
    const pulse = (now * .22) % 1;
    for (let k = 0; k < drawn; k++) {
      const a = show[k] * (.34 + .3 * clamp((bd[k] + td[k]) / 2 + .5, 0, 1)) * (st.N > 30 ? .72 : 1);
      const g = ctx.createLinearGradient(bx[k], by[k], tx[k], ty[k]);
      g.addColorStop(0, rgba('brass', a)); g.addColorStop(1, rgba(st.tone, a));
      ctx.strokeStyle = g; ctx.lineWidth = 1;
      ctx.beginPath(); ctx.moveTo(bx[k], by[k]); ctx.lineTo(tx[k], ty[k]); ctx.stroke();
      const f = 1 - (pulse + k / st.N) % 1, f2 = Math.min(1, f + .07);
      ctx.strokeStyle = rgba('ivory', show[k] * .8 * Math.sin(Math.PI * f)); ctx.lineWidth = 1.7;
      ctx.beginPath(); ctx.moveTo(lerp(bx[k], tx[k], f), lerp(by[k], ty[k], f)); ctx.lineTo(lerp(bx[k], tx[k], f2), lerp(by[k], ty[k], f2)); ctx.stroke();
    }

    /* phase trails along the polygon */
    for (let c = 0; c < 3; c++) {
      let prev = null;
      for (let i = 0; i <= 26; i++) {
        const u = (st.runner + c * st.N / 3 - i * Math.min(.055, st.N * .0022) * 1.6 + st.N * 2) % st.N;
        const [k, f] = ringAngle(u), j = (k + 1) % st.N;
        if (bx[k] === undefined || bx[j] === undefined) continue;
        const p = [lerp(bx[k], bx[j], f), lerp(by[k], by[j], f)];
        if (prev) {
          ctx.strokeStyle = rgba('brass', (1 - i / 26) ** 1.6); ctx.lineWidth = 4.2 * (1 - i / 30);
          ctx.beginPath(); ctx.moveTo(prev[0], prev[1]); ctx.lineTo(p[0], p[1]); ctx.stroke();
        } else dot(ctx, p[0], p[1], 2.9, 'ivory', 1);
        prev = p;
      }
    }
    ctx.globalCompositeOperation = 'source-over';

    for (let k = 0; k < drawn; k++) {
      const near = clamp(bd[k] * .5 + .6, .3, 1), r = st.N > 30 ? 1.8 : 2.7;
      ctx.fillStyle = rgba('brass', show[k] * near);
      ctx.beginPath(); ctx.arc(bx[k], by[k], r, 0, TAU); ctx.fill();
      dot(ctx, tx[k], ty[k], st.N > 30 ? 1.7 : 2.4, st.tone, show[k] * clamp(td[k] * .5 + .7, .4, 1));
    }

    /* labels */
    const small = wide ? 15 : 13;
    const every = st.N <= 14 ? 1 : Math.ceil(st.N / 8);
    for (let k = 0; k < st.N; k += every) {
      if (show[k] < .6 || (k === head && st.N <= 14)) continue;
      flat(ring[k], 1.09, LOW);
      text(ctx, `$x_{${k}}$`, X, Y + 5, { size: small, align: 'center', color: rgba('ivory', show[k] * clamp(D * .45 + .62, .35, .95)) });
    }
    {
      const k = (head + (nose > .5 ? 0 : 0)) % st.N, j = (k + 1) % st.N;
      flat(lerp(ring[k], k + 1 === st.N ? TAU : ring[j], .5), .7, LOW);
      text(ctx, `$x_{${k}}^{m−1}x_{${j}}$`, X, Y + 6, { size: small + 6, align: 'center', color: rgba('brass', 1), halo: rgba('ink', .85) });
    }
    at(0, HIGH, 0);
    text(ctx, '$X_e^n$', X - R * .66, Y - R * .46, { size: wide ? 27 : 20, align: 'right', color: rgba(st.tone, 1) });
    at(0, LOW, 0);
    text(ctx, '$Y_m^n$', X - R * 1.02, Y + R * .72, { size: wide ? 27 : 20, align: 'right', color: rgba('brass', 1) });
    at(0, .04, 0);
    const mx = X + R * (wide ? 1.08 : 1.2), my = Y - (wide ? 6 : 14);
    ctx.strokeStyle = rgba('silver', .8); ctx.lineWidth = 1.1; ctx.setLineDash([3, 4]);
    ctx.beginPath(); ctx.moveTo(mx, my - 20); ctx.lineTo(mx, my + 20); ctx.stroke(); ctx.setLineDash([]);
    for (const o of [0, 6]) { ctx.beginPath(); ctx.moveTo(mx - 4, my + 16 + o); ctx.lineTo(mx, my + 21 + o); ctx.lineTo(mx + 4, my + 16 + o); ctx.stroke(); }
    if (wide) { text(ctx, 'Shioda’s', mx + 12, my - 2, { size: 15, color: rgba('silver', 1) }); text(ctx, 'covering', mx + 12, my + 16, { size: 15, color: rgba('silver', 1) }); }
  });

  choose(20);
  top.set(topTo); ring.set(ringTo); show.set(showTo);
  hero.poke();
})();

/* ---------- 2. Euclid, for real, on 2^{kp}-1 and 3^{kp}-1 ---------- */

(() => {
  const canvas = $('#gcd'), line = $('#gcd-line'), button = $('#run-gcd'), choices = $('#p-choice');
  const PRIMES = [11, 19, 31, 631, 5009, 10007];
  PRIMES.forEach(p => {
    const l = document.createElement('label');
    l.innerHTML = `<input type="radio" name="p" value="${p}"${p === 10007 ? ' checked' : ''}><span>${fmt(p)}</span>`;
    choices.append(l);
  });

  const powMod = (b, k, m) => { let r = 1; b %= m; while (k) { if (k & 1) r = r * b % m; b = b * b % m; k = Math.floor(k / 2); } return r; };
  const prime = n => { if (n < 2) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; };
  const log10 = v => { if (v <= 0n) return 0; const s = v.toString(16), h = s.slice(0, 12); return (s.length - h.length) * Math.log10(16) + Math.log10(parseInt(h, 16)); };
  const sup = v => `<sup>${v}</sup>`;

  const rand = noise(4177);
  const STARS = [0, 1].map(() => Array.from({ length: 340 }, () => ({ a: rand() * TAU, r: Math.sqrt(rand()), u: rand(), s: .5 + rand() ** 3 * 1.7, v: (.35 + rand() * .65) * (rand() < .5 ? -1 : 1), d: rand() })));

  let sim;
  function named(K, p) {
    const out = [];
    const test = q => {
      const two = q !== 2 && powMod(2, K, q) === 1, three = q !== 3 && powMod(3, K, q) === 1;
      if ((two || three) && prime(q)) out.push({ q, two, three });
    };
    [2, 3, 5, 7, 11, 13].filter(q => q % (2 * p) !== 1).forEach(test);
    for (let q = 2 * p + 1; q < 400000; q += 2 * p) test(q);
    return out;
  }

  function reset() {
    const p = +$('input[name=p]:checked').value, k = +$('input[name=expo]:checked').value, K = k * p;
    const digits = [Math.floor(K * LOG2) + 1, Math.floor(K * LOG3) + 1];
    const stars = named(K, p);
    let i2 = 0, i3 = 0;
    for (const s of stars) {
      if (s.two && s.three) s.side = 0;
      else if (s.two) { s.side = -1; s.i = i2++; } else { s.side = 1; s.i = i3++; }
    }
    sim = {
      p, k, K, digits, stars: stars.filter(s => s.side === 0 || s.i < 6), state: 'idle',
      left: 1, shown: 1, steps: 0, expected: Math.max(8, Math.round(.5843 * K)), q: [], trace: [], t: 0, core: 0, g: 0, cur: digits.slice(), lead: ''
    };
    line.innerHTML = p === 11
      ? `<i>p</i> = 11 fails the theorem’s hypothesis: 2<i>p</i> + 1 = 23 and 8<i>p</i> + 1 = 89 are prime.`
      : `2${sup(fmt(K))} − 1 has ${fmt(digits[0])} digits and 3${sup(fmt(K))} − 1 has ${fmt(digits[1])}. Neither is factored.`;
    button.disabled = false;
    view.poke();
  }

  function run() {
    if (sim.state === 'done') { const keep = sim; reset(); if (keep.p !== sim.p) return; }
    if (sim.state === 'run') return;
    const K = BigInt(sim.K);
    sim.A = (1n << K) - 1n;
    sim.B = 3n ** K - 1n;
    Object.assign(sim, { state: 'run', a: sim.B, b: sim.A, u0: 0n, u1: 1n, t: 0, began: performance.now(), life: sim.steps ? 0 : 2.4 + Math.min(3.4, sim.K / 9000) });
    button.disabled = true;
    line.textContent = 'Dividing, taking the remainder, and dividing again.';
    if (calm()) { while (sim.state === 'run') advance(Infinity, 1e9); sim.shown = 0; sim.core = 1; }
    view.poke();
  }

  function advance(target, budget) {
    const from = performance.now();
    while (sim.steps < target && sim.b > 0n) {
      const q = sim.a / sim.b, r = sim.a - q * sim.b, u = sim.u0 - q * sim.u1;
      sim.a = sim.b; sim.b = r; sim.u0 = sim.u1; sim.u1 = u;
      sim.q.push(Math.log2(Number(q)));
      sim.steps++;
      if ((sim.steps & 15) === 0 && performance.now() - from > budget) break;
    }
    const digitsNow = log10(sim.a);
    sim.left = clamp(digitsNow / (sim.K * LOG2), 0, 1);
    const w = log10(sim.u0 < 0n ? -sim.u0 : sim.u0);
    sim.trace.push([sim.steps, digitsNow, w]);
    sim.lead = digitsNow > 6 ? `${(10 ** (digitsNow % 1)).toFixed(6)} × 10^{${fmt(Math.floor(digitsNow))}}` : `${sim.a}`;
    if (sim.b === 0n) finish();
  }

  function finish() {
    const { A, B, a: g, u0: u, p, k, K, steps } = sim;
    const rest = g - u * A, v = rest / B, holds = u * A + v * B === g;
    const factors = [];
    let n = Number(g);
    for (let d = 2; n > 1; d++) while (n % d === 0) { factors.push(d); n /= d; }
    sim.g = Number(g); sim.factors = factors; sim.left = 0; sim.state = 'done'; sim.expected = steps;
    sim.pass = sim.g === (k === 4 ? 5 : 7);
    const witness = Math.floor(log10(u < 0n ? -u : u)) + 1;
    sim.a = sim.b = sim.u0 = sim.u1 = sim.A = sim.B = null;
    button.disabled = false;
    const head = `gcd(2${sup(fmt(K))} − 1, 3${sup(fmt(K))} − 1) = <b>${fmt(sim.g)}</b> after ${fmt(steps)} division steps.`;
    const check = holds ? ` The Bézout identity <i>u</i>·<i>A</i> + <i>v</i>·<i>B</i> = ${fmt(sim.g)} holds, with <i>u</i> of ${fmt(witness)} digits.` : ' The Bézout check failed.';
    const extra = p === 11
      ? (k === 4
        ? ` That is 5 · 23: the prime 23 = 2<i>p</i> + 1 divides both. Dimension <i>n</i> = 20 is settled by enumeration of its 22 denominators instead, 253 = 11 · 23 among them.`
        : ` That is ${factors.join(' · ')}, where 23 = 2<i>p</i> + 1 and 67 = 6<i>p</i> + 1 divide both. The theorem leaves <i>p</i> = 11 to direct enumeration.`)
      : '';
    line.innerHTML = head + check + extra;
  }

  button.addEventListener('click', run);
  $$('input[name=expo]').forEach(i => i.addEventListener('change', reset));
  choices.addEventListener('change', () => { reset(); if (!calm()) run(); });

  const view = stage(canvas, (s, dt, now) => {
    const { ctx, w, h } = s;
    if (sim.state === 'run') {
      sim.t += dt;
      const f = clamp(sim.t / sim.life, 0, 1), curve = f < .5 ? 2 * f * f : 1 - (2 - 2 * f) ** 2 / 2;
      advance(f >= 1 ? Infinity : Math.floor(sim.expected * curve), 9);
      if (sim.state === 'run' && f >= 1) view.poke();
    }
    sim.shown = ease(sim.shown, sim.left, sim.state === 'done' ? 5 : 12, dt);
    sim.core = ease(sim.core, sim.state === 'done' ? 1 : 0, 3.4, dt);

    const slim = w < 700;
    const traceH = slim ? 62 : 74;
    const cx = w / 2, cy = (h - traceH - 40) * .5 + (slim ? 22 : 14);
    const unit = Math.min(h - traceH - 90, w * (slim ? .56 : .5)) * .5;
    const scale = Math.sqrt(sim.shown);
    const coreR = slim ? 34 : 44;
    const rA = lerp(coreR, unit * .8, scale), rB = lerp(coreR, unit * .8 * Math.sqrt(LOG3 / LOG2), scale);
    const gap = unit * (slim ? .56 : .82) * scale;
    const ax = cx - gap, bxx = cx + gap * .9;
    sky(ctx, w, h, .35 * (1 - sim.core * .4));

    /* the two divisor fields */
    ctx.globalCompositeOperation = 'lighter';
    STARS.forEach((field, side) => {
      const x0 = side ? bxx : ax, R = side ? rB : rA, tone = side ? 'silver' : 'brass';
      const alive = 1 - sim.core;
      ctx.strokeStyle = rgba(tone, .75 * alive + .1); ctx.lineWidth = 1.2;
      ctx.beginPath(); ctx.arc(x0, cy, R, 0, TAU); ctx.stroke();
      ctx.strokeStyle = rgba(tone, .22 * alive); ctx.lineWidth = .8;
      ctx.beginPath(); ctx.arc(x0, cy, R * 1.045, 0, TAU); ctx.stroke();
      ctx.beginPath();
      for (let i = 0; i < 90; i++) {
        const a = TAU * i / 90 + now * .02 * (side ? -1 : 1), q = i % 6 ? 1.02 : 1.045;
        ctx.moveTo(x0 + Math.cos(a) * R, cy + Math.sin(a) * R); ctx.lineTo(x0 + Math.cos(a) * R * q, cy + Math.sin(a) * R * q);
      }
      ctx.stroke();
      for (const st of field) {
        const lost = smooth(sim.shown - .02, sim.shown + .1, st.u * .94);
        const a = st.a + now * .05 * st.v, rr = st.r * .97 * R * (1 + lost * 1.1);
        const x = x0 + Math.cos(a) * rr, y = cy + Math.sin(a) * rr;
        const al = (.35 + .6 * st.d) * (1 - lost);
        if (al < .02) continue;
        ctx.fillStyle = rgba(tone, al);
        ctx.fillRect(x - st.s / 2, y - st.s / 2, st.s, st.s);
      }
    });

    /* the lens they share */
    const d = bxx - ax;
    if (d < rA + rB && sim.core < .98) {
      const a1 = Math.acos(clamp((d * d + rA * rA - rB * rB) / (2 * d * rA || 1), -1, 1));
      const a2 = Math.acos(clamp((d * d + rB * rB - rA * rA) / (2 * d * rB || 1), -1, 1));
      ctx.beginPath(); ctx.arc(ax, cy, rA, -a1, a1); ctx.arc(bxx, cy, rB, Math.PI - a2, Math.PI + a2); ctx.closePath();
      ctx.fillStyle = rgba('emerald', .1 * (1 - sim.core)); ctx.fill();
      ctx.strokeStyle = rgba('emerald', .8 * (1 - sim.core)); ctx.lineWidth = 1.5; ctx.stroke();
    }

    /* quotient corona: one tick per angular bin, length from the partial quotients */
    if (sim.q.length) {
      const total = Math.max(sim.steps, sim.expected), bins = Math.min(720, total);
      const base = lerp(Math.max(rA, rB) * 1.09, coreR + 16, sim.core);
      const peak = new Float32Array(bins);
      for (let i = 0; i < sim.q.length; i++) { const b = Math.floor(i / total * bins); if (sim.q[i] > peak[b]) peak[b] = sim.q[i]; }
      const gain = lerp(2.2, unit * .052, sim.core);
      ctx.strokeStyle = rgba('brass', lerp(.45, .8, sim.core)); ctx.lineWidth = bins > 300 ? 1 : 1.8;
      ctx.beginPath();
      for (let i = 0; i < bins; i++) {
        if (i / bins > sim.steps / total) break;
        const a = -Math.PI / 2 + TAU * i / bins, len = 3 + Math.min(peak[i], 13) * gain;
        ctx.moveTo(cx + Math.cos(a) * base, cy + Math.sin(a) * base);
        ctx.lineTo(cx + Math.cos(a) * (base + len), cy + Math.sin(a) * (base + len));
      }
      ctx.stroke();
    }
    ctx.globalCompositeOperation = 'source-over';

    /* labelled primes */
    const lens = sim.stars.filter(q => q.side === 0);
    for (const q of sim.stars) {
      let x, y, tone, a;
      if (q.side === 0) {
        const i = lens.indexOf(q);
        x = (ax + rA + bxx - rB) / 2; y = cy + (i - (lens.length - 1) / 2) * (slim ? 30 : 38) * (.4 + .6 * scale);
        tone = 'emerald'; a = 1 - sim.core;
      } else {
        const ang = q.side < 0 ? Math.PI + (q.i % 2 ? 1 : -1) * (.16 + q.i * .16) : (q.i % 2 ? 1 : -1) * (.12 + q.i * .15);
        const x0 = q.side < 0 ? cx - unit * (slim ? .56 : .82) : cx + unit * (slim ? .5 : .74);
        const R0 = unit * .8 * (q.side < 0 ? 1 : Math.sqrt(LOG3 / LOG2)), rr = R0 * (.5 + (q.i % 3) * .17);
        x = x0 + Math.cos(ang) * rr; y = cy + Math.sin(ang) * rr;
        tone = q.side < 0 ? 'brass' : 'silver'; a = lerp(slim ? 0 : .3, 1, smooth(.1, .95, sim.shown)) * (1 - sim.core * .35);
        if (slim && q.i > 2) continue;
      }
      if (a < .03) continue;
      dot(ctx, x, y, 2.6, tone, a);
      text(ctx, fmt(q.q), x + 9, y + 5, { size: slim ? 12 : 14, face: MONO, color: rgba(q.side === 0 ? 'emerald' : 'ivory', a) });
    }

    /* the core */
    if (sim.core > .01) {
      const tone = sim.pass ? 'emerald' : 'brass', c = sim.core;
      const g = ctx.createRadialGradient(cx, cy, 0, cx, cy, coreR * 1.02);
      g.addColorStop(0, rgba(tone, .42 * c)); g.addColorStop(1, rgba(tone, .1 * c));
      ctx.fillStyle = `rgba(${RGB.ink},${c})`; ctx.beginPath(); ctx.arc(cx, cy, coreR, 0, TAU); ctx.fill();
      ctx.fillStyle = g; ctx.beginPath(); ctx.arc(cx, cy, coreR, 0, TAU); ctx.fill();
      ctx.strokeStyle = rgba(tone, c); ctx.lineWidth = 2; ctx.stroke();
      const label = fmt(sim.g), size = label.length > 3 ? 21 : label.length > 1 ? 32 : 52;
      text(ctx, label, cx, cy + size * .34, { size, face: DISPLAY, weight: 600, align: 'center', color: rgba('ivory', c) });
    }

    /* the numbers themselves */
    const ly = slim ? 24 : 36, off = slim ? 14 : Math.max(24, cx - unit * 2.15);
    text(ctx, `$2^{${fmt(sim.K)}} − 1$`, off, ly, { size: slim ? 18 : 24, color: rgba('brass', 1) });
    text(ctx, `${fmt(sim.digits[0])} digits`, off, ly + (slim ? 20 : 25), { size: slim ? 12.5 : 15, face: MONO, color: rgba('silver', 1) });
    text(ctx, `$3^{${fmt(sim.K)}} − 1$`, w - off, ly, { size: slim ? 18 : 24, align: 'right', color: rgba('ivory', 1) });
    text(ctx, `${fmt(sim.digits[1])} digits`, w - off, ly + (slim ? 20 : 25), { size: slim ? 12.5 : 15, face: MONO, align: 'right', color: rgba('silver', 1) });

    /* trace: remainder digits fall as witness digits rise */
    const tw = Math.min(760, w - 40), x0 = cx - tw / 2, y0 = h - 30, most = sim.K * LOG2;
    ctx.strokeStyle = rgba('silver', .4); ctx.lineWidth = 1;
    ctx.beginPath(); ctx.moveTo(x0, y0 + .5); ctx.lineTo(x0 + tw, y0 + .5); ctx.stroke();
    if (sim.trace.length > 1 || sim.state === 'done') {
      const total = Math.max(sim.steps, sim.expected);
      [[1, 'ivory'], [2, 'brass']].forEach(([ix, tone]) => {
        ctx.strokeStyle = rgba(tone, .95); ctx.lineWidth = 1.7; ctx.beginPath();
        ctx.moveTo(x0, ix === 1 ? y0 - traceH : y0);
        for (const row of sim.trace) ctx.lineTo(x0 + tw * row[0] / total, y0 - traceH * clamp(row[ix] / (most * (ix === 2 ? LOG3 / LOG2 : 1)), 0, 1));
        ctx.stroke();
      });
      const fs = slim ? 12.5 : 14.5;
      text(ctx, 'remainder digits', x0 + 4, y0 - traceH - 8, { size: fs, color: rgba('ivory', 1) });
      text(ctx, 'witness digits', x0 + tw - 4, y0 - traceH - 8, { size: fs, align: 'right', color: rgba('brass', 1) });
      const mid = sim.state === 'done' ? `${fmt(sim.steps)} steps` : `step ${fmt(sim.steps)}${slim ? '' : `:  $r = ${sim.lead}$`}`;
      text(ctx, mid, cx, y0 + 21, { size: slim ? 13 : 15, face: MONO, align: 'center', color: rgba('silver', 1) });
    } else {
      text(ctx, 'Remainder and witness digits, by step', cx, y0 + 21, { size: slim ? 13 : 15, align: 'center', color: rgba('silver', 1) });
    }
  });

  reset();
})();

/* ---------- 3. the scale: 224 dimensions on a zooming logarithmic ruler ---------- */

(() => {
  const canvas = $('#dome'), slider = $('#zoom'), stops = $('#stops'), line = $('#scale-line');
  const ARCS = [
    ...DIMS.map(d => [d.n, TONE[d.status]]),
    ...LARGE_ENUMERATED.map(n => [n, 'emerald']),
    ...FAMILY_2P.map(d => [d.n, 'emerald']),
    ...FAMILY_2PM.filter(d => d.n > 126).map(d => [d.n, 'emerald']),
    ...FAMILY_4PM.filter(d => d.n > 126).map(d => [d.n, 'emerald'])
  ].map(([n, tone]) => ({ n, tone, x: sizeOf(n) })).sort((a, b) => a.x - b.x);
  const STOPS = [
    { n: 12, up: .86, big: '$10^{4.5}$', html: `<b>n = 12.</b> The five sets from <i>n</i> = 4 to 12 have largest member <i>e</i> = 32,766. Pastrana and Villaflor computed up to 10<sup>7</sup> for <i>n</i> = 4 and 6, and up to 10<sup>6</sup> for <i>n</i> = 8 and 10.` },
    { n: 58, up: .72, big: '$2.3058 × 10^{18}$', html: `<b>n = 58.</b> <i>e</i> = ${fmt(mersenne(60))}. All 4,551 denominators of exact order 60 close over ℤ, up to this value.` },
    { n: 126, up: .6, big: '$6.8056 × 10^{38}$', html: `<b>n = 126.</b> <i>e</i> = ${fmt(mersenne(128))}. The largest dimension determined by enumeration: 508 of 508 denominators close.` },
    { n: 1260, up: .5, big: '$10^{380}$', html: `<b>n = 1,260.</b> <i>p</i> = 631. Settled by the two GCDs, with no factorisation of the integers involved.` },
    { n: 10016, up: .4, big: '$10^{3,016}$', html: `<b>n = 10,016.</b> <i>p</i> = 5,009. The Bézout witness has 14,339 digits.` },
    { n: 20012, up: .3, big: '$10^{6,025.1}$', html: `<b>n = 20,012.</b> <i>p</i> = 10,007. The largest of the 208 zero-exception dimensions; the statement covers every degree <i>m</i>.` }
  ].map(s => ({ ...s, x: sizeOf(s.n) }));
  const W0 = 5.4, W1 = 6420;
  const windowAt = z => W0 * (W1 / W0) ** z;
  const zoomFor = x => clamp(Math.log(x / .9 / W0) / Math.log(W1 / W0), 0, 1);
  const st = { z: zoomFor(STOPS[1].x), to: zoomFor(STOPS[1].x), focus: null, rate: 2.2 };

  STOPS.forEach(s => {
    const b = document.createElement('button');
    b.type = 'button'; b.textContent = `n = ${fmt(s.n)}`;
    b.addEventListener('click', () => { st.to = zoomFor(s.x); st.rate = 1.9; slider.value = Math.round(st.to * 1000); view.poke(); if (calm()) focus(); });
    s.button = b;
    stops.append(b);
  });

  function focus() {
    const goal = windowAt(st.to) * .9;
    const s = STOPS.reduce((a, b) => Math.abs(Math.log(b.x / goal)) < Math.abs(Math.log(a.x / goal)) ? b : a);
    slider.setAttribute('aria-valuetext', `window to ten to the ${Math.round(windowAt(st.to))}`);
    if (s === st.focus) return;
    st.focus = s;
    STOPS.forEach(o => o.button.setAttribute('aria-pressed', o === s));
    line.innerHTML = s.html;
  }

  slider.value = Math.round(st.z * 1000);
  slider.addEventListener('input', () => { st.to = slider.value / 1000; st.rate = 9; view.poke(); });
  let drag = null;
  canvas.addEventListener('pointerdown', e => { drag = { x: e.clientX, z: st.to }; canvas.setPointerCapture(e.pointerId); });
  canvas.addEventListener('pointermove', e => {
    if (!drag) return;
    st.to = clamp(drag.z - (e.clientX - drag.x) / canvas.clientWidth * 1.1, 0, 1); st.rate = 12;
    slider.value = Math.round(st.to * 1000); view.poke();
  });
  const end = () => { drag = null; };
  canvas.addEventListener('pointerup', end); canvas.addEventListener('pointercancel', end);

  const view = stage(canvas, (s, dt, now) => {
    const { ctx, w, h } = s;
    st.z = ease(st.z, st.to, st.rate, dt);
    focus();
    const slim = w < 700, x0 = slim ? 18 : clamp(w * .05, 20, 80), y0 = h - 46, span = w - x0 * 2;
    const W = windowAt(st.z), px = span / W, reach = Math.hypot(w, h);
    sky(ctx, w, y0, .7);

    ctx.save();
    ctx.beginPath(); ctx.rect(0, 0, w, y0); ctx.clip();
    ctx.lineCap = 'butt';
    let prev = -9;
    for (const a of ARCS) {
      const r = a.x * px;
      if (r < 3 || r > reach) { prev = r; continue; }
      const crowd = clamp((r - prev) / 5, .22, 1), hot = st.focus && a.n === st.focus.n;
      prev = r;
      const age = smooth(3, 40, r);
      ctx.strokeStyle = rgba(a.tone, (hot ? 1 : .5 * crowd) * age); ctx.lineWidth = hot ? 2.6 : 1;
      ctx.beginPath(); ctx.arc(x0, y0, r, -Math.PI / 2, 0); ctx.stroke();
      if (hot) { ctx.strokeStyle = rgba(a.tone, .13 * age); ctx.lineWidth = 14; ctx.stroke(); }
    }
    for (const [x, label] of [[6, slim ? '' : 'computed to $10^6$, $n = 8, 10$'], [7, slim ? '' : 'computed to $10^7$, $n = 4, 6$']]) {
      const r = x * px, al = smooth(60, 260, r) * (1 - smooth(reach * .7, reach, r));
      if (al < .02) continue;
      ctx.setLineDash([2, 6]); ctx.strokeStyle = rgba('brass', .9 * al); ctx.lineWidth = 1.4;
      ctx.beginPath(); ctx.arc(x0, y0, r, -Math.PI / 2, 0); ctx.stroke(); ctx.setLineDash([]);
      if (label && r < span) text(ctx, label, x0 + r + 8, y0 - 12 - (x === 6 ? 22 : 0), { size: 14, color: rgba('brass', al) });
    }
    ctx.restore();

    /* ruler: every decade of spacing fades in as it becomes readable */
    ctx.strokeStyle = rgba('brass', .9); ctx.lineWidth = 1.2;
    ctx.beginPath(); ctx.moveTo(0, y0 + .5); ctx.lineTo(w, y0 + .5); ctx.stroke();
    const labelled = new Set();
    for (const base of [1000, 100, 10, 1, .1]) for (const mul of [5, 2, 1]) {
      const step = base * mul, gapPx = step * px;
      if (gapPx < 6) continue;
      const tickA = smooth(6, 26, gapPx), textA = smooth(slim ? 52 : 66, slim ? 80 : 110, gapPx);
      for (let i = 1; i * step <= W * 1.12; i++) {
        const v = i * step, id = v.toFixed(1), x = x0 + v * px;
        ctx.strokeStyle = rgba('brass', .8 * tickA); ctx.lineWidth = 1;
        ctx.beginPath(); ctx.moveTo(x, y0); ctx.lineTo(x, y0 + 5 + 7 * smooth(20, 120, gapPx)); ctx.stroke();
        if (textA > .02 && step >= 1 && !labelled.has(id) && x < w - 16) {
          labelled.add(id);
          text(ctx, `$10^{${fmt(v)}}$`, x, y0 + 33, { size: slim ? 13 : 15, align: 'center', color: rgba('silver', textA) });
        }
      }
    }

    /* milestones */
    const boxes = [];
    const order = [st.focus, ...STOPS.filter(m => m !== st.focus).reverse()];
    for (const m of order) {
      const r = m.x * px;
      if (r < 40 || r > span * 1.06) continue;
      const hot = m === st.focus, sin = Math.min(Math.sin(m.up), (y0 - (slim ? 96 : 110)) / r);
      const x = x0 + r * Math.sqrt(1 - sin * sin), y = y0 - r * sin;
      const tone = m.n === 58 ? 'cerulean' : 'emerald', a = smooth(40, 110, r);
      const size = hot ? (slim ? 25 : 40) : (slim ? 15 : 18), sub = hot ? (slim ? 14 : 17) : (slim ? 12.5 : 14);
      const face = DISPLAY;
      const wide = layout(ctx, m.big, size, 500, face).width;
      const flip = x + wide + 26 > w;
      const box = [flip ? x - wide - 20 : x + 8, y - size, wide + 14, size + sub + 14];
      if (box[0] < 4 || boxes.some(b => box[0] < b[0] + b[2] && b[0] < box[0] + box[2] && box[1] < b[1] + b[3] && b[1] < box[1] + box[3])) { dot(ctx, x, y, 2.6, tone, a); continue; }
      boxes.push(box);
      if (hot) {
        const beat = calm() ? .5 : (now * .5) % 1;
        ctx.strokeStyle = rgba(tone, (1 - beat) * .8); ctx.lineWidth = 1.2;
        ctx.beginPath(); ctx.arc(x, y, 5 + beat * 20, 0, TAU); ctx.stroke();
      }
      dot(ctx, x, y, hot ? 4.6 : 3, tone, a);
      ctx.fillStyle = `rgba(${RGB.chart},${.82 * a})`;
      ctx.fillRect(box[0] + 2, box[1] - 2, box[2] - 4, box[3]);
      const lx = flip ? x - 14 : x + 14, align = flip ? 'right' : 'left';
      text(ctx, m.big, lx, y + 1, { size, face, weight: 500, align, color: rgba('ivory', a) });
      text(ctx, `$n = ${fmt(m.n)}$`, lx, y + sub + 6, { size: sub, align, color: rgba(hot ? 'brass' : 'silver', a) });
    }
  });

  const digits = $('.digits');
  digits.addEventListener('toggle', () => {
    const out = $('#digits');
    if (digits.open && !out.textContent) out.textContent = mersenne(20014).toString();
  });
})();

/* ---------- 4. the ledger shell and the three families ---------- */

(() => {
  const canvas = $('#shell'), folio = $('#folio'), strip = $('#strip'), tabs = $('#ledger-tabs');
  const MARKS = {
    zero: '<svg class="mark mark-zero" viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="12" r="8"/><path d="m8.4 12.2 2.5 2.5 4.9-5.2"/></svg>',
    class: '<svg class="mark mark-class" viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="12" r="8"/><circle cx="12" cy="12" r="2.4"/></svg>',
    rose: '<svg class="mark mark-rose" viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="12" r="8"/><path d="m6.4 17.6 11.2-11.2"/></svg>'
  };
  const mix = { block: 1, '2p': 0, '2pm': 0, '4pm': 0 };
  const pick = { block: 28, '2p': FAMILY_2P.length - 1, '2pm': 5, '4pm': 5 };
  const st = { mode: 'block', hover: -1, hand: 0, lift: new Float64Array(31) };
  const CLASSES = [1, 7, 11, 13, 17, 19, 23, 29];

  const row = (k, v) => `<div><dt>${k}</dt><dd>${v}</dd></div>`;
  const cert = c => `<code>${c.replace(/_/g, '_<wbr>')}</code>`;
  const split = n => { for (let d = 2; d * d <= n; d++) if (n % d === 0) return `${fmt(n)} = ${fmt(d)} × ${fmt(n / d)}`; return `${fmt(n)}, prime`; };
  const power = n => `10<sup>${fmt(sizeOf(n).toFixed(1))}</sup>`;

  function writeBlock(d) {
    const words = { zero: 'Zero exceptions', class: 'Classified, with a named remainder', rose: 'Excluded: one open class' };
    folio.innerHTML = `<h3><i>n</i> = ${d.n}</h3><p class="status">${MARKS[d.status]}${words[d.status]}</p><p>${d.note}</p><dl>`
      + row('Ring', `<i>N</i> = ${d.N} coordinates`)
      + row('Denominators', d.n === 58 ? '4,551 at exact order 60' : fmt(d.size))
      + (d.open.length ? row('Still open', `<i>e</i> = ${d.open.map(o => o.replace(/^\d{4,}/, v => fmt(+v))).join(', ')}`) : '')
      + row('Mersenne <i>e<sub>N</sub></i>', fmt(mersenne(d.N)))
      + (d.primes ? row('Candidate primes', `${d.primes} checked, ${d.rejected} rejected`) : row('Candidate primes', 'none needed in Lean'))
      + (d.modules.length ? row(d.modules.length > 1 ? 'Lean modules' : 'Lean module', d.modules.map(moduleLink).join('')) + row('Certificate', cert(d.cert)) : '')
      + '</dl>';
  }

  function writeFamily(mode, d) {
    const zero = `<p class="status">${MARKS.zero}Zero exceptions</p>`;
    if (mode === '2p') {
      folio.innerHTML = `<h3><i>n</i> = ${fmt(d.n)}</h3>${zero}<p><i>p</i> = ${fmt(d.p)}, in the class ${d.p % 30} mod 30. Two GCDs settle the dimension; 2<sup>${fmt(4 * d.p)}</sup> − 1 is not factored.</p><dl>`
        + row('Mersenne size', `<i>e</i> ≈ ${power(d.n)}`)
        + row('Composite neighbours', [2, 4, 8].map(k => split(k * d.p + 1)).join('<br>'))
        + row('GCDs', '5 at exponent 4<i>p</i>, 7 at 6<i>p</i>')
        + row('Lean module', moduleLink(d.mod))
        + row('Family', '176 dimensions verified by GCD, and 17 by enumeration for <i>p</i> = 3 to 61') + '</dl>';
    } else if (mode === '2pm') {
      const listed = d.n === 96 ? ['Set listed in full', '153 of 153 denominators close; 43 candidate primes'] : d.m === 1 ? ['Set listed in full', `${DIMS.find(x => x.n === d.n).size} denominators, all closed`] : ['GCDs', `5 at exponent 4<i>p</i>², 7 at 6<i>p</i>²`];
      folio.innerHTML = `<h3><i>n</i> = ${fmt(d.n)}</h3>${zero}<p><i>N</i> = 2 · ${d.p}${d.m > 1 ? `<sup>${d.m}</sup>` : ''}. ${d.m > 1 ? 'Orders divisible by <i>p</i> synchronize across the prime powers of <i>e</i>, and the argument for <i>N</i> = 2<i>p</i> extends.' : 'The first power, with the set determined by enumeration.'}</p><dl>`
        + row('Mersenne size', `<i>e</i> ≈ ${power(d.n)}`) + row(...listed)
        + row('Lean module', moduleLink(d.mod))
        + row('Master lemmas', cert('cert_2pm_prime_power_zero_factoring_master_all_p_ge_11'))
        + row('Scope', 'every prime <i>p</i> ≥ 11 and every <i>m</i> ≥ 1 satisfying the GCD conditions; verified for <i>n</i> = 720 and 1,920') + '</dl>';
    } else {
      folio.innerHTML = `<h3><i>n</i> = ${fmt(d.n)}</h3>${zero}<p><i>N</i> = 4 · ${fmt(d.p)}. ${d.p === 19 ? 'The first zero-exception dimension of this shape after <i>n</i> = 10.' : 'The GCDs involve powers of 2, 3 and 5.'}</p><dl>`
        + row('Mersenne size', `<i>e</i> ≈ ${power(d.n)}`)
        + (d.p === 19 ? row('Set listed in full', '140 of 140 denominators close; 55 candidate primes') : row('GCD witnesses', '18 pairwise and 7 triple, across the five dimensions'))
        + row('Lean module', moduleLink(d.mod))
        + row('Master lemmas', cert('cert_4pm_third_zero_factoring_infinite_family_master_all_p_ge_19'))
        + row('Scope', 'every prime <i>p</i> ≥ 19 and every <i>m</i> ≥ 1 satisfying the GCD conditions; verified for five dimensions') + '</dl>';
    }
  }

  const LISTS = { block: DIMS, '2p': FAMILY_2P, '2pm': FAMILY_2PM, '4pm': FAMILY_4PM };

  function select(i, mode = st.mode) {
    if (mode !== st.mode) {
      st.mode = mode; st.hover = -1;
      $$('button', tabs).forEach(b => b.setAttribute('aria-pressed', b.dataset.mode === mode));
    }
    pick[mode] = i;
    const d = LISTS[mode][i];
    if (mode === 'block') writeBlock(d); else writeFamily(mode, d);
    $$('button', strip).forEach((b, k) => b.setAttribute('aria-pressed', mode === 'block' && k === i));
    view.poke();
  }

  DIMS.forEach((d, i) => {
    const b = document.createElement('button');
    b.type = 'button'; b.className = d.status; b.textContent = d.n;
    b.setAttribute('aria-label', `n = ${d.n}, ${d.status === 'zero' ? 'zero exceptions' : d.status === 'rose' ? 'excluded' : 'classified'}`);
    b.addEventListener('click', () => select(i, 'block'));
    strip.append(b);
  });
  tabs.addEventListener('click', e => { const b = e.target.closest('button'); if (b) select(pick[b.dataset.mode], b.dataset.mode); });

  /* node positions, in units of the dial radius */
  const xMax = sizeOf(62);
  const rim = n => .3 + .7 * sizeOf(n) / xMax;
  const counts = {};
  const NODES = {
    '2p': FAMILY_2P.map(d => {
      const c = CLASSES.indexOf(d.p % 30), k = counts[c] = (counts[c] || 0) + 1;
      const a = -Math.PI / 2 + TAU * (c + (((k * .618034) % 1) - .5) * .8) / 8;
      const r = .2 + .8 * Math.log(d.p / 60) / Math.log(10007 / 60);
      return [Math.cos(a) * r, Math.sin(a) * r];
    }),
    '2pm': FAMILY_2PM.map(d => {
      const a = -Math.PI / 2 + TAU * [7, 19, 31].indexOf(d.p) / 3, r = d.m === 1 ? .4 : .74;
      return [Math.cos(a) * r, Math.sin(a) * r];
    }),
    '4pm': FAMILY_4PM.map((d, i) => {
      const a = -Math.PI / 2 + TAU * i / 6, r = .28 + .62 * Math.log(d.n / 74) / Math.log(5970 / 74);
      return [Math.cos(a) * r, Math.sin(a) * r];
    })
  };

  const geometry = s => ({ cx: s.w / 2, cy: s.h / 2, R: Math.min(s.w, s.h) / 2 - (s.w < 500 ? 34 : 50) });
  function hit(ev) {
    const b = canvas.getBoundingClientRect(), { cx, cy, R } = geometry(view);
    const x = ev.clientX - b.left - cx, y = ev.clientY - b.top - cy;
    if (st.mode === 'block') {
      const r = Math.hypot(x, y);
      if (r < R * .22 || r > R + 48) return -1;
      return Math.floor((((Math.atan2(y, x) + Math.PI / 2 + Math.PI / 31) % TAU) + TAU) % TAU / TAU * 31) % 31;
    }
    let best = -1, near = 26;
    NODES[st.mode].forEach(([nx, ny], i) => { const d = Math.hypot(nx * R - x, ny * R - y); if (d < near) { near = d; best = i; } });
    return best;
  }
  canvas.addEventListener('pointermove', e => { st.hover = hit(e); canvas.style.cursor = st.hover < 0 ? 'default' : 'pointer'; view.poke(); });
  canvas.addEventListener('pointerleave', () => { st.hover = -1; view.poke(); });
  canvas.addEventListener('click', e => { const i = hit(e); if (i >= 0) select(i); });

  const view = stage(canvas, (s, dt, now) => {
    const { ctx } = s, { cx, cy, R } = geometry(s), slim = s.w < 500;
    for (const m in mix) mix[m] = ease(mix[m], m === st.mode ? 1 : 0, 6, dt);
    ctx.save(); ctx.translate(cx, cy);

    /* limb shared by all views */
    ctx.strokeStyle = rgba('brass', .55); ctx.lineWidth = 1;
    ctx.beginPath(); ctx.arc(0, 0, R * .235, 0, TAU); ctx.stroke();

    if (mix.block > .01) {
      const A = mix.block, step = TAU / 31, goal = step * pick.block;
      let d = ((goal - st.hand) % TAU + TAU * 1.5) % TAU - Math.PI;
      st.hand = calm() ? goal : st.hand + d * (1 - Math.exp(-7 * dt));
      DIMS.forEach((dim, i) => {
        const on = i === pick.block, over = i === st.hover && st.mode === 'block';
        st.lift[i] = ease(st.lift[i], on ? 1 : over ? .45 : 0, 10, dt);
        const lift = st.lift[i], tone = TONE[dim.status], mid = -Math.PI / 2 + step * i;
        const a0 = mid - step / 2 + .012, a1 = mid + step / 2 - .012, r0 = R * .26, r1 = R * rim(dim.n) + lift * 5;
        ctx.beginPath(); ctx.arc(0, 0, r1, a0, a1); ctx.arc(0, 0, r0, a1, a0, true); ctx.closePath();
        ctx.fillStyle = rgba(tone, A * (.13 + .6 * lift)); ctx.fill();
        ctx.strokeStyle = rgba(tone, A * (.6 + .4 * lift)); ctx.lineWidth = 1 + lift * .6; ctx.stroke();
        ctx.strokeStyle = on ? rgba('ink', A * .45) : rgba(tone, A * .38); ctx.lineWidth = .8;
        for (let e = 2; e < sizeOf(dim.n); e += 2) { ctx.beginPath(); ctx.arc(0, 0, R * (.3 + .7 * e / xMax), a0, a1); ctx.stroke(); }
        if (dim.n === 58) { ctx.strokeStyle = rgba('brass', A); ctx.lineWidth = 2; ctx.beginPath(); ctx.arc(0, 0, r1 + 5, a0, a1); ctx.stroke(); }
        const lr = r1 + (slim ? 13 : 18) + (dim.n === 58 ? 4 : 0);
        text(ctx, String(dim.n), Math.cos(mid) * lr, Math.sin(mid) * lr + 5, { size: slim ? 11.5 : 14, face: MONO, align: 'center', weight: on ? 600 : 400, color: rgba(on ? 'brass' : 'ivory', A * (on ? 1 : .88)) });
        dim.open.forEach((_, k) => {
          const or = lr + (slim ? 11 : 15) + k * (slim ? 6 : 8);
          ctx.strokeStyle = rgba(tone, A); ctx.lineWidth = 1.3;
          ctx.beginPath(); ctx.arc(Math.cos(mid) * or, Math.sin(mid) * or, slim ? 1.9 : 2.5, 0, TAU); ctx.stroke();
        });
      });
      const h = st.hand - Math.PI / 2;
      ctx.strokeStyle = rgba('brass', A); ctx.lineWidth = 1.6;
      ctx.beginPath(); ctx.moveTo(Math.cos(h) * R * .195, Math.sin(h) * R * .195); ctx.lineTo(Math.cos(h) * R * .255, Math.sin(h) * R * .255); ctx.stroke();
      const cur = DIMS[pick.block];
      text(ctx, String(cur.n), 0, R * (slim ? .025 : .045), { size: R * .17, face: DISPLAY, align: 'center', weight: 500, color: rgba('ivory', A) });
      text(ctx, `$N = ${cur.N}$`, 0, R * (slim ? .14 : .125), { size: Math.max(12, R * .05), align: 'center', color: rgba('silver', A) });
    }

    if (mix['2p'] > .01) {
      const A = mix['2p'];
      const ringR = p => R * (.2 + .8 * Math.log(p / 60) / Math.log(10007 / 60));
      ctx.lineWidth = 1;
      for (const p of [100, 300, 1000, 3000, 10000]) {
        ctx.strokeStyle = rgba('brass', A * (p === 1000 || p === 10000 ? .5 : .22));
        ctx.beginPath(); ctx.arc(0, 0, ringR(p), 0, TAU); ctx.stroke();
      }
      CLASSES.forEach((c, i) => {
        const a = -Math.PI / 2 + TAU * (i + .5) / 8, m = -Math.PI / 2 + TAU * i / 8;
        ctx.strokeStyle = rgba('brass', A * .3);
        ctx.beginPath(); ctx.moveTo(Math.cos(a) * R * .235, Math.sin(a) * R * .235); ctx.lineTo(Math.cos(a) * R, Math.sin(a) * R); ctx.stroke();
        text(ctx, `≡ ${c}`, Math.cos(m) * (R + (slim ? 18 : 26)), Math.sin(m) * (R + (slim ? 16 : 24)) + 5, { size: slim ? 13 : 16, align: 'center', color: rgba('ivory', A) });
      });
      for (const p of [300, 1000, 3000]) {
        const a = -Math.PI / 2 + TAU * .5 / 8, r = ringR(p);
        text(ctx, `$p = ${fmt(p)}$`, Math.cos(a) * r + 5, Math.sin(a) * r - 5, { size: slim ? 11 : 13, color: rgba('silver', A) });
      }
      NODES['2p'].forEach(([x, y], i) => {
        const on = i === pick['2p'], over = i === st.hover && st.mode === '2p';
        const tw = calm() ? .8 : .7 + .3 * Math.sin(now * 1.3 + i * 1.7);
        dot(ctx, x * R, y * R, on ? 5 : over ? 4 : slim ? 1.9 : 2.4, on ? 'brass' : 'emerald', A * (on || over ? 1 : tw));
        if (on) { ctx.strokeStyle = rgba('brass', A); ctx.lineWidth = 1.3; ctx.beginPath(); ctx.arc(x * R, y * R, 11, 0, TAU); ctx.stroke(); }
      });
      text(ctx, '176', 0, R * (slim ? .02 : .04), { size: R * .14, face: DISPLAY, align: 'center', weight: 500, color: rgba('ivory', A) });
      text(ctx, slim ? 'primes' : 'primes, mod 30', 0, R * (slim ? .13 : .115), { size: Math.max(11.5, R * .044), align: 'center', color: rgba('silver', A) });
    }

    const labelled = (mode, core) => {
      const A = mix[mode];
      if (A < .01) return;
      core(A);
      NODES[mode].forEach(([x, y], i) => {
        const d = LISTS[mode][i], on = i === pick[mode], over = i === st.hover && st.mode === mode;
        dot(ctx, x * R, y * R, on ? 6 : over ? 5.4 : 4.2, on ? 'brass' : 'emerald', A);
        if (on) { ctx.strokeStyle = rgba('brass', A); ctx.lineWidth = 1.3; ctx.beginPath(); ctx.arc(x * R, y * R, 13, 0, TAU); ctx.stroke(); }
        if (slim && Math.abs(x) > .05) {
          text(ctx, `$n = ${fmt(d.n)}$`, x * R, y * R + (y > 0 ? -17 : 29), { size: 14, align: 'center', color: rgba(on ? 'brass' : 'ivory', A), halo: rgba('ink', .8 * A) });
          return;
        }
        const right = x > -.05;
        text(ctx, `$n = ${fmt(d.n)}$`, x * R + (right ? 19 : -19), y * R + 6, { size: slim ? 14 : 18, align: right ? 'left' : 'right', color: rgba(on ? 'brass' : 'ivory', A) });
      });
    };
    labelled('2pm', A => {
      [.4, .74, 1].forEach((r, i) => {
        ctx.setLineDash(i === 2 ? [3, 7] : []);
        ctx.strokeStyle = rgba('brass', A * (i === 2 ? .5 : .42)); ctx.lineWidth = 1;
        ctx.beginPath(); ctx.arc(0, 0, R * r, 0, TAU); ctx.stroke();
        text(ctx, i === 2 ? '$m = 3$, not verified' : `$m = ${i + 1}$`, 0, R * r + 19, { size: slim ? 12.5 : 15, align: 'center', color: rgba('silver', A) });
      });
      ctx.setLineDash([]);
      [7, 19, 31].forEach((p, i) => {
        const a = -Math.PI / 2 + TAU * i / 3;
        ctx.strokeStyle = rgba('brass', A * .75); ctx.lineWidth = 1.2;
        ctx.beginPath(); ctx.moveTo(Math.cos(a) * R * .235, Math.sin(a) * R * .235); ctx.lineTo(Math.cos(a) * R * .74, Math.sin(a) * R * .74); ctx.stroke();
        text(ctx, `$p = ${p}$`, Math.cos(a) * R * .87, Math.sin(a) * R * .87 + 5, { size: slim ? 14 : 17, align: 'center', color: rgba('silver', A) });
      });
      text(ctx, '$2p^{m}$', 0, R * .05, { size: R * .13, align: 'center', color: rgba('ivory', A) });
    });
    labelled('4pm', A => {
      for (const n of [100, 1000]) {
        const r = R * (.28 + .62 * Math.log(n / 74) / Math.log(5970 / 74));
        ctx.strokeStyle = rgba('brass', A * .42); ctx.lineWidth = 1;
        ctx.beginPath(); ctx.arc(0, 0, r, 0, TAU); ctx.stroke();
      }
      ctx.strokeStyle = rgba('brass', A * .55); ctx.beginPath(); ctx.arc(0, 0, R, 0, TAU); ctx.stroke();
      NODES['4pm'].forEach(([x, y], i) => {
        const l = Math.hypot(x, y), ux = x / l, uy = y / l;
        ctx.strokeStyle = rgba('brass', A * .75); ctx.lineWidth = 1.2;
        ctx.beginPath(); ctx.moveTo(ux * R * .235, uy * R * .235); ctx.lineTo(x * R, y * R); ctx.stroke();
        text(ctx, `$p = ${fmt(FAMILY_4PM[i].p)}$`, ux * (R + (slim ? 10 : 24)), uy * (R + 22) + 5, { size: slim ? 12.5 : 16, align: 'center', color: rgba('silver', A) });
      });
      text(ctx, '$4p^{m}$', 0, R * .05, { size: R * .13, align: 'center', color: rgba('ivory', A) });
    });
    ctx.restore();
  });

  select(28, 'block');
  st.hand = TAU * 28 / 31;

  $('#open-list').innerHTML = DIMS.filter(d => d.open.length).map(d =>
    `<li><button type="button" class="${d.status}" data-n="${d.n}">n = ${d.n}</button><span>e = ${d.n === 6 ? '204' : d.open.map(v => fmt(+v)).join(', ')}</span></li>`).join('');
  $('#open-list').addEventListener('click', e => {
    const b = e.target.closest('button');
    if (!b) return;
    select(DIMS.findIndex(d => d.n === +b.dataset.n), 'block');
    $('#ledger').scrollIntoView();
  });
})();

/* ---------- 5. trust map ---------- */

(() => {
  const canvas = $('#diagram'), layers = $('#layers'), line = $('#layer-line'), questions = $('#questions');
  /* id: main label, sub label, layer, wide position, narrow position */
  const NODES = {
    X: ['$X_{md}^n$', 'Fermat variety', 'B', [.17, .13], [.24, .07]],
    Y: ['$Y_m^n$', 'Klein hypersurface', 'B', [.83, .13], [.76, .07]],
    E: ['$e ∈ ℰ^{n}$', 'finite set, every $m$', 'AB', [.17, .53], [.24, .44]],
    Z: ['Hodge classes', 'algebraic for every $m$', 'AB', [.83, .53], [.76, .44]],
    CUT: ['Prime cutoffs', '2,199 of 2,199', 'A', [.07, .9], [.14, .66]],
    CRT: ['Enumeration', 'and factor lists', 'B', [.24, .9], [.33, .84]],
    GCD: ['Two GCDs', '5 and 7, by Bézout', 'A', [.42, .9], [.47, .7]],
    KUB: ['Kubert identities', 'exact, over ℤ', 'A', [.72, .9], [.86, .68]],
    CYC: ['Published cycles', 'Aoki, Kang, Lefschetz', 'B', [.91, .9], [.56, .95]],
    F: ['Fermat sixfolds', '$d = 44, 51, 52$', 'F', [.5, .32], [.5, .25]]
  };
  const ARROWS = [
    ['X', 'Y', 'B', 'Shioda’s covering'],
    ['X', 'E', 'B', 'one character per $e$'],
    ['Y', 'Z', 'B', 'descent'],
    ['E', 'Z', 'AB', 'every class closes'],
    ['CUT', 'E', 'A'], ['CRT', 'E', 'B'], ['GCD', 'E', 'A'],
    ['KUB', 'Z', 'A'], ['CYC', 'Z', 'B']
  ];
  const FERMAT = [
    ['$n = 4$', '$e = 156$', 'surface $(1, 39, 55, 61)$', 'Lefschetz (1,1)', 'B'],
    ['$n = 6$', '$e = 102$', '$D_e + S_e$ over ℤ', 'rank check', 'B'],
    ['$n = 6$', '$e = 510$', 'Mersenne identity', 'in Lean', 'A'],
    ['$n = 6$', '$e = 204$', '$ξ_{68}$, still open', 'excluded', 'R'],
    ['$n = 8$', '$e = 220$', '$2ξ_{55}$, no $ξ_{44}$', 'in Lean', 'A'],
    ['$n = 10$', '$e = 52, 156$', '$D_e + S_e$ over ℤ', 'rank check', 'B']
  ];
  const FOCUS = {
    all: { line: 'Green arrows are checked by the Lean kernel. Brass arrows are cited theorems or external computation. The conclusion requires both.' },
    A: { line: 'Layer A holds 95 theorems in 19 modules: cutoffs, GCD witnesses and Kubert identities, on the three standard axioms.' },
    B: { line: 'Layer B holds Shioda’s covering, the Pastrana–Villaflor reduction, published cycle theorems, and the factor lists and enumeration.' },
    F: { line: 'No arrow enters from the separate results on d = 44, 51, 52. Each related denominator in n = 4, 6, 8 and 10 reduces elsewhere.' },
    q1: { nodes: ['X', 'Y', 'E', 'CUT'], arrows: ['XY', 'XE', 'CUTE'], line: 'Every degree reduces to a residue, and the cutoffs make the set of denominators finite.' },
    q2: { nodes: ['CUT', 'CRT', 'E'], arrows: ['CUTE', 'CRTE'], line: 'Theorem 3.3+ belongs to the cutoffs. The enumeration that uses it lies outside Lean.' },
    q3: { nodes: ['CUT', 'CRT', 'GCD', 'E'], arrows: ['CUTE', 'CRTE', 'GCDE'], line: 'Completeness of the set rests on three inputs, one of them external to Lean.' },
    q4: { nodes: ['E', 'Z'], arrows: ['EZ'], rose: true, line: 'In dimension 6 the closing arrow fails at one denominator, e = 204.' },
    q5: { line: 'The certified components. The remainder is argued in the manuscript or cited.' },
    q7: { nodes: [], arrows: [], line: 'The timestamp fixes a date. It is no part of the argument.' }
  };
  const lit = {}, arrowLit = {};
  for (const id in NODES) lit[id] = 1;
  ARROWS.forEach(a => { arrowLit[a[0] + a[1]] = 1; });
  const st = { focus: 'all', alt: 0, rose: 0 };

  function wants(layer) {
    if (st.focus === 'all') return 1;
    const key = st.focus === 'q5' ? 'A' : st.focus;
    return layer.includes(key) ? 1 : .3;
  }
  function setFocus(f, from) {
    st.focus = f;
    line.textContent = FOCUS[f].line;
    $$('button', layers).forEach(b => b.setAttribute('aria-pressed', b.dataset.focus === f));
    if (from !== 'question') $$('details', questions).forEach(d => { if (f === 'F' ? d.dataset.focus === 'F' : d.open) d.open = f === 'F' && d.dataset.focus === 'F'; });
    view.poke();
  }
  layers.addEventListener('click', e => { const b = e.target.closest('button'); if (b) setFocus(b.dataset.focus, 'layer'); });
  $$('details', questions).forEach(d => {
    $('summary', d).addEventListener('click', () => setTimeout(() => setFocus(d.open ? d.dataset.focus : 'all', 'question')));
  });

  const tone = l => l === 'A' ? 'emerald' : l === 'B' ? 'brass' : l === 'R' ? 'rose' : l === 'F' ? 'silver' : 'ivory';

  function arrow(ctx, x1, y1, x2, y2, color, width) {
    const a = Math.atan2(y2 - y1, x2 - x1), hs = 8;
    ctx.strokeStyle = color; ctx.lineWidth = width; ctx.lineCap = 'round'; ctx.lineJoin = 'round';
    ctx.beginPath(); ctx.moveTo(x1, y1); ctx.lineTo(x2, y2);
    ctx.moveTo(x2 - Math.cos(a - .42) * hs, y2 - Math.sin(a - .42) * hs); ctx.lineTo(x2, y2); ctx.lineTo(x2 - Math.cos(a + .42) * hs, y2 - Math.sin(a + .42) * hs);
    ctx.stroke();
  }

  const view = stage(canvas, (s, dt, now) => {
    const { ctx, w, h } = s, slim = w < 700, spec = FOCUS[st.focus];
    st.alt = ease(st.alt, st.focus === 'F' ? 1 : 0, 5, dt);
    st.rose = ease(st.rose, spec.rose ? 1 : 0, 6, dt);
    const main = slim ? 17 : clamp(w * .02, 20, 27), sub = slim ? 12.5 : 15.5;
    const base = 1 - st.alt;

    if (base > .01) {
      const box = {};
      for (const id in NODES) {
        const [label, under, layer, wide, narrow] = NODES[id];
        const goal = spec.nodes ? (spec.nodes.includes(id) ? 1 : .34) : id === 'F' ? (st.focus === 'all' ? .8 : .25) : wants(layer);
        lit[id] = ease(lit[id], goal, 7, dt);
        const [px, py] = slim ? narrow : wide, isMath = label[0] === '$';
        const size = id === 'F' || (!isMath && !'Z'.includes(id)) ? main * .86 : isMath ? main * 1.35 : main;
        const half = Math.max(layout(ctx, label, size, 500, DISPLAY).width, layout(ctx, under, sub, 400, SERIF).width) / 2;
        const x = clamp(px * w, half + 6, w - half - 6), y = py * h;
        box[id] = { x, y, hw: half + 12, hh: slim ? 25 : 34, size };
      }
      for (const [from, to, layer, label] of ARROWS) {
        const id = from + to, a = box[from], b = box[to];
        const goal = spec.arrows ? (spec.arrows.includes(id) ? 1 : .15) : wants(layer);
        arrowLit[id] = ease(arrowLit[id], goal, 7, dt);
        const dx = b.x - a.x, dy = b.y - a.y;
        const edge = n => Math.min(n.hw / Math.abs(dx || 1e-6), n.hh / Math.abs(dy || 1e-6));
        const t0 = Math.min(edge(a), .45), t1 = 1 - Math.min(edge(b), .45);
        const x1 = a.x + dx * t0, y1 = a.y + dy * t0, x2 = a.x + dx * t1, y2 = a.y + dy * t1;
        const L = arrowLit[id] * base, blocked = id === 'EZ' && st.rose > .02;
        const c = blocked && st.rose > .5 ? 'rose' : tone(layer);
        if (blocked) {
          const mx = lerp(x1, x2, .5);
          ctx.strokeStyle = rgba(c, L); ctx.lineWidth = 2; ctx.lineCap = 'round';
          const gapW = 16 * st.rose;
          ctx.beginPath(); ctx.moveTo(x1, y1); ctx.lineTo(mx - gapW, y1); ctx.moveTo(mx - gapW, y1 - 9); ctx.lineTo(mx - gapW, y1 + 9); ctx.stroke();
          ctx.setLineDash([2, 7]); ctx.beginPath(); ctx.moveTo(mx + gapW, y1); ctx.lineTo(x2, y2); ctx.stroke(); ctx.setLineDash([]);
        } else {
          arrow(ctx, x1, y1, x2, y2, rgba(c, L * .95), 1.1 + arrowLit[id] * .7);
          if (!calm() && arrowLit[id] > .6) for (let k = 0; k < 2; k++) {
            const f = (now * .24 + k * .5 + (from.length * .13)) % 1;
            dot(ctx, lerp(x1, x2, f), lerp(y1, y2, f), 2.1, c, L * Math.sin(Math.PI * f));
          }
        }
        if (label) {
          const flat = Math.abs(dy) < 4, words = blocked && st.rose > .5 ? '$e = 204$ stops here' : label;
          if (flat) text(ctx, words, (x1 + x2) / 2, y1 - (slim ? 31 : 13), { size: slim ? 12.5 : 16.5, align: 'center', color: rgba(c === 'ivory' ? 'silver' : c, L) });
          else {
            const left = a.x < w / 2;
            if (slim && id === 'YZ') text(ctx, words, x1 - 9, lerp(y1, y2, .8), { size: 12.5, align: 'right', color: rgba(c, L) });
            else if (slim) { text(ctx, 'one character', x1 + 8, lerp(y1, y2, .76), { size: 12.5, color: rgba(c, L) }); text(ctx, 'per $e$', x1 + 8, lerp(y1, y2, .76) + 16, { size: 12.5, color: rgba(c, L) }); }
            else text(ctx, words, x1 + (left ? 14 : -14), (y1 + y2) / 2 + 5, { size: 16.5, align: left ? 'left' : 'right', color: rgba(c, L) });
          }
        }
      }
      for (const id in NODES) {
        const [label, under, layer] = NODES[id], b = box[id], L = lit[id] * base;
        const stamp = id === 'F' && st.focus === 'q7';
        const one = stamp ? 'RFC 3161 timestamp' : label, two = stamp ? 'timing only' : under;
        const al = stamp ? base : L;
        if (id === 'F') {
          ctx.setLineDash([3, 6]); ctx.strokeStyle = rgba('silver', al * .8); ctx.lineWidth = 1.1;
          ctx.beginPath(); ctx.ellipse(b.x, b.y - 2, b.hw + (slim ? 4 : 26), slim ? 34 : 48, 0, 0, TAU); ctx.stroke(); ctx.setLineDash([]);
        }
        const math = one[0] === '$';
        text(ctx, one, b.x, b.y + (math ? 4 : 0), { size: b.size, face: math ? SERIF : DISPLAY, weight: math ? 400 : 500, align: 'center', color: rgba(layer === 'A' && !stamp ? 'emerald' : layer === 'F' ? 'silver' : 'ivory', al) });
        text(ctx, two, b.x, b.y + (slim ? 18 : 24) + (id === 'X' || id === 'Y' ? (slim ? 7 : 12) : 0), { size: sub, align: 'center', color: rgba('silver', al) });
      }
    }

    if (st.alt > .01) {
      const A = st.alt, fx = slim ? w * .5 : w * .13, fy = slim ? h * .07 : h * .5;
      const head = slim ? 17 : clamp(w * .018, 19, 25);
      ctx.setLineDash([3, 6]); ctx.strokeStyle = rgba('silver', A); ctx.lineWidth = 1.2;
      ctx.beginPath(); ctx.ellipse(fx, fy - 4, slim ? 112 : Math.min(138, w * .115), slim ? 34 : 62, 0, 0, TAU); ctx.stroke(); ctx.setLineDash([]);
      text(ctx, 'Fermat sixfolds', fx, fy - 3, { size: head, face: DISPLAY, weight: 500, align: 'center', color: rgba('ivory', A) });
      text(ctx, '$d = 44, 51, 52$', fx, fy + (slim ? 17 : 23), { size: slim ? 14 : 17, align: 'center', color: rgba('silver', A) });
      FERMAT.forEach(([n, e, to, how, layer], i) => {
        const y = slim ? h * (.24 + i * .135) : h * (.1 + i * .16);
        const mx = slim ? 12 : w * .4, dx = slim ? w * .47 : w * .68, c = tone(layer);
        const nw = text(ctx, n, mx, y, { size: slim ? 16 : head, color: rgba('ivory', A) });
        const ew = text(ctx, e, slim ? mx : mx + Math.max(nw, 70) + 14, slim ? y + 20 : y, { size: slim ? 14 : head * .86, color: rgba('silver', A) });
        const start = slim ? mx + Math.max(nw, ew) + 12 : mx + Math.max(nw, 70) + ew + 32;
        arrow(ctx, start, y - 5, dx - 16, y - 5, rgba(c, A), 1.7);
        if (!calm()) { const f = (now * .3 + i * .17) % 1; dot(ctx, lerp(start, dx - 16, f), y - 5, 2.1, c, A * Math.sin(Math.PI * f)); }
        text(ctx, to, dx, y, { size: slim ? 15 : head * .92, color: rgba(c, A) });
        text(ctx, how, dx, y + (slim ? 19 : 23), { size: slim ? 12.5 : 15.5, color: rgba('silver', A) });
        if (!slim) {
          const ex = mx - 18, ey = y - 5, sx = fx + Math.min(138, w * .115) + 8, sy = lerp(fy, ey, .28);
          const qx = lerp(sx, ex, .5), qy = lerp(sy, ey, .5), a = Math.atan2(ey - sy, ex - sx);
          ctx.strokeStyle = rgba('silver', A * .6); ctx.lineWidth = 1.1; ctx.setLineDash([2, 6]);
          ctx.beginPath(); ctx.moveTo(sx, sy); ctx.lineTo(qx, qy); ctx.stroke(); ctx.setLineDash([]);
          ctx.strokeStyle = rgba('silver', A); ctx.lineWidth = 1.6;
          ctx.beginPath(); ctx.moveTo(qx - Math.sin(a) * 7, qy + Math.cos(a) * 7); ctx.lineTo(qx + Math.sin(a) * 7, qy - Math.cos(a) * 7); ctx.stroke();
        }
      });
      if (slim) {
        const y = h * .16;
        ctx.strokeStyle = rgba('silver', A); ctx.lineWidth = 1.6;
        ctx.beginPath(); ctx.moveTo(fx - 9, y); ctx.lineTo(fx + 9, y); ctx.stroke();
        text(ctx, 'no arrow leaves it', fx + 18, y + 4, { size: 13, color: rgba('silver', A) });
      }
    }
  });

  setFocus('all', 'layer');
})();

/* ---------- module table, wayfinding, maths ---------- */

$('#modules').innerHTML = MODULES.map(([i, what]) =>
  `<tr><td>${moduleLink(i)}</td><td>${what}</td><td class="num">5</td></tr>`).join('');

const navLinks = $$('.mast nav a');
const sections = new IntersectionObserver(entries => {
  for (const e of entries) {
    if (!e.isIntersecting) continue;
    navLinks.forEach(a => { if (a.hash === `#${e.target.id}`) a.setAttribute('aria-current', 'true'); else a.removeAttribute('aria-current'); });
  }
}, { rootMargin: '-45% 0px -50% 0px' });
$$('main > section[id]').forEach(sec => sections.observe(sec));

if (window.renderMathInElement) {
  for (const el of $$('.tex')) el.textContent = 'display' in el.dataset ? `\\[${el.dataset.tex}\\]` : `\\(${el.dataset.tex}\\)`;
  window.renderMathInElement(document.body, {
    delimiters: [{ left: '\\[', right: '\\]', display: true }, { left: '\\(', right: '\\)', display: false }],
    throwOnError: false
  });
}
})();
