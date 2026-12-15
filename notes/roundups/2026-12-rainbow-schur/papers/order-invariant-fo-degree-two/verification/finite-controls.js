'use strict';

const assert = require('node:assert/strict');

function graph(n, labels) {
  return { adj: Array.from({ length: n }, () => new Set()), labels };
}
function add(g, a, b) {
  assert(a !== b && !g.adj[a].has(b));
  g.adj[a].add(b); g.adj[b].add(a);
}
function del(g, a, b) {
  assert(g.adj[a].delete(b) && g.adj[b].delete(a));
}
function railPair(a, b, cycleA, cycleB) {
  const g = graph(a.length + b.length, a.concat(b));
  for (const [off, n, cyc] of [[0, a.length, cycleA], [a.length, b.length, cycleB]]) {
    for (let i = 0; i < n - 1; ++i) add(g, off + i, off + i + 1);
    if (cyc) add(g, off, off + n - 1);
  }
  return g;
}
function directedPaths(g, len, low = 0, high = g.adj.length) {
  const output = [];
  function visit(xs) {
    if (xs.length === len) { output.push(xs); return; }
    for (const y of g.adj[xs.at(-1)]) if (!xs.includes(y)) visit(xs.concat(y));
  }
  for (let i = low; i < high; ++i) visit([i]);
  return output;
}
function word(g, path) { return path.map(v => g.labels[v]).join(''); }
function pathMultiset(g, len) {
  return directedPaths(g, len).map(p => word(g, p)).sort().join(',');
}
function profile(g, radius) {
  const seqs = [];
  for (let v = 0; v < g.adj.length; ++v) {
    const rays = [];
    for (let next of g.adj[v]) {
      let prev = v, s = '';
      for (let j = 0; j < radius; ++j) {
        s += g.labels[next];
        const w = [...g.adj[next]].find(k => k !== prev);
        if (w === undefined) break;
        prev = next; next = w;
      }
      rays.push(s);
    }
    seqs.push(g.labels[v] + ':' + rays.sort().join('/'));
  }
  return seqs.sort().join(',');
}
function connected(g) {
  const visited = new Set([0]), queue = [0];
  for (const v of queue) for (const w of g.adj[v]) if (!visited.has(w)) {
    visited.add(w); queue.push(w);
  }
  return visited.size === g.adj.length;
}
function switches(n, L, radius) {
  assert(n > L + 1 && L > 2 * radius + 1);
  const words = Array.from({ length: 2 ** n }, (_, i) => i.toString(2).padStart(n, '0').split(''));
  let tests = 0;
  for (const a of words) for (const b of words) for (const [cA, cB] of [[true, true], [true, false]]) {
    const g = railPair(a, b, cA, cB);
    const before = [pathMultiset(g, L + 1), profile(g, radius)];
    const left = directedPaths(g, L + 1, 0, n);
    const right = directedPaths(g, L + 1, n, 2 * n);
    const byWord = new Map();
    for (const p of right) {
      const k = word(g, p.slice(0, L));
      if (!byWord.has(k)) byWord.set(k, []);
      byWord.get(k).push(p);
    }
    for (const p of left) for (const q of byWord.get(word(g, p.slice(0, L))) ?? []) {
      const [u, U, v, V] = [p[L - 1], p[L], q[L - 1], q[L]];
      del(g, u, U); del(g, v, V); add(g, u, V); add(g, v, U);
      assert(connected(g));
      assert(g.adj.every(vs => vs.size <= 2));
      assert.equal(g.adj.filter(vs => vs.size === 1).length, cB ? 0 : 2);
      assert.equal(pathMultiset(g, L + 1), before[0]);
      assert.equal(profile(g, radius), before[1]);
      del(g, u, V); del(g, v, U); add(g, u, U); add(g, v, V);
      ++tests;
    }
  }
  return tests;
}
function flagEndpoints(L) {
  const counts = [0, 0];
  for (let b = 0; b < 2 ** (L - 1); ++b) {
    const g = graph(2 * L, Array(2 * L).fill('0'));
    for (let i = 0; i < L - 1; ++i) for (let t = 0; t < 2; ++t)
      add(g, 2 * i + t, 2 * (i + 1) + (t ^ ((b >> i) & 1)));
    const walk = [0];
    while (walk.at(-1) < 2 * (L - 1)) {
      const prev = walk.at(-2);
      walk.push([...g.adj[walk.at(-1)]].find(x => x !== prev));
    }
    const parity = b.toString(2).replace(/0/g, '').length % 2;
    assert.equal(walk.at(-1) % 2, parity);
    ++counts[parity];
  }
  return counts;
}
function matchings(xs) {
  if (!xs.length) return [[]];
  const [a, ...rest] = xs;
  return rest.flatMap((b, i) => matchings(rest.filter((_, j) => i !== j)).map(m => [[a, b], ...m]));
}
function pairingSwaps(n) {
  const ms = matchings(Array.from({ length: n }, (_, i) => i));
  let total = 0;
  for (const initial of ms) for (const target of ms) {
    const mate = Array(n).fill(-1);
    for (const [a, b] of initial) { mate[a] = b; mate[b] = a; }
    let count = 0;
    for (const [a, b] of target) if (mate[a] !== b) {
      const c = mate[a], d = mate[b];
      assert.equal(new Set([a, b, c, d]).size, 4);
      mate[a] = b; mate[b] = a; mate[c] = d; mate[d] = c; ++count;
    }
    assert(count <= n / 2 - 1);
    assert(target.every(([a, b]) => mate[a] === b && mate[b] === a));
    ++total;
  }
  return total;
}


function petersen() {
  const e = [];
  for (let i = 0; i < 5; ++i) e.push([i, (i + 1) % 5], [i, i + 5], [i + 5, (i + 2) % 5 + 5]);
  return e;
}
function near(g, a, b, limit, ignoreA = -1, ignoreB = -1) {
  const d = new Map([[a, 0]]), q = [a];
  for (const x of q) {
    if (x === b) return true;
    if (d.get(x) === limit) continue;
    for (const y of g.adj[x]) {
      if ((x === ignoreA && y === ignoreB) || (x === ignoreB && y === ignoreA)) continue;
      if (!d.has(y)) { d.set(y, d.get(x) + 1); q.push(y); }
    }
  }
  return false;
}
function regularGirth(g, d, girth) {
  return g.adj.every((ns, a) => ns.size === d &&
    [...ns].every(b => b < a || !near(g, a, b, girth - 2, a, b)));
}
function extractPetersen() {
  const blocks = 150, k = 10;
  const g = graph(blocks * k, Array(blocks * k).fill('0'));
  const H = petersen();
  for (let i = 0; i < blocks; ++i) {
    for (const [a, b] of H) if (a !== 0 || b !== 1) add(g, i * k + a, i * k + b);
    add(g, i * k + 1, ((i + 1) % blocks) * k);
  }
  assert(connected(g) && regularGirth(g, 3, 5));
  const centers = Array.from({ length: k }, (_, i) => 15 * k * i);
  for (let i = 0; i < k; ++i) for (let j = i + 1; j < k; ++j)
    assert(!near(g, centers[i], centers[j], 12));
  const ports = centers.map(a => [...g.adj[a]]);
  let steps = 0;
  for (const [a, b] of H) {
    const A = centers[a], B = centers[b], x = ports[a].shift(), y = ports[b].shift();
    del(g, A, x); del(g, B, y);
    const tips = [A, B, x, y];
    for (let i = 0; i < 4; ++i) for (let j = i + 1; j < 4; ++j)
      assert(!near(g, tips[i], tips[j], 2));
    add(g, A, B); add(g, x, y);
    assert(regularGirth(g, 3, 5)); ++steps;
  }
  assert(centers.every(v => [...g.adj[v]].every(w => centers.includes(w))));
  assert(H.every(([a, b]) => g.adj[centers[a]].has(centers[b])));
  return { hostVertices: blocks * k, targetVertices: k, switches: steps };
}

const result = {
  endSwitchCases: switches(6, 4, 1),
  flagParityCases: flagEndpoints(7),
  perfectMatchingPairs: pairingSwaps(8),
  highGirthExtraction: extractPetersen(),
};
assert.deepEqual(result, { endSwitchCases: 49152, flagParityCases: [32, 32], perfectMatchingPairs: 11025, highGirthExtraction: { hostVertices: 1500, targetVertices: 10, switches: 15 } });
console.log(JSON.stringify(result));
