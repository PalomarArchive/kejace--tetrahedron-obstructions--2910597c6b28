const POLYTOPES = [
  { id: 'd0T', family: 'd0', label: 'd0T (unit triangle)', pts: [[0,0,1],[0,1,0],[1,0,0]], note: 'MV(d0F, N) = MV(d0R, N) = 1 · dim 2' },
  { id: 'd0MinusT', family: 'd0', label: 'd0MinusT (negated triangle)', pts: [[0,0,-1],[0,-1,0],[-1,0,0]], note: 'MV(d0F, N) = MV(d0R, N) = 1 · dim 2' },
  { id: 'd0D2', family: 'd0', label: 'd0D2 (4-vertex)', pts: [[0,0,1],[0,1,1],[1,0,0],[1,0,1]], note: 'MV(d0F, N) = MV(d0R, N) = 1 · dim 3' },
  { id: 'd0D3', family: 'd0', label: 'd0D3 (4-vertex)', pts: [[0,1,0],[0,1,1],[1,0,0],[1,1,0]], note: 'MV(d0F, N) = MV(d0R, N) = 1 · dim 3' },
  { id: 'b0B1', family: 'b0', label: 'b0B1 (4-vertex)', pts: [[0,0,1],[0,1,0],[0,1,1],[1,0,1]], note: 'MV(b0F, N) = MV(b0R, N) = 1 · dim 3' },
  { id: 'b0B2', family: 'b0', label: 'b0B2 (4-vertex)', pts: [[0,1,0],[1,0,0],[1,0,1],[1,1,0]], note: 'MV(b0F, N) = MV(b0R, N) = 1 · dim 3' },
  { id: 'b0B3', family: 'b0', label: 'b0B3 (triangle)', pts: [[0,1,1],[0,2,0],[1,0,1]], note: 'MV(b0F, N) = MV(b0R, N) = 1 · dim 2' },
  { id: 'b0B4', family: 'b0', label: 'b0B4 (triangle)', pts: [[0,2,0],[1,0,1],[1,1,0]], note: 'MV(b0F, N) = MV(b0R, N) = 1 · dim 2' },
];

let curIdx = 0, yaw = 0.65, pitch = 0.42, dragging = false, lx = 0, ly = 0;

function project(p, cx, cy, scale) {
  const [x, y, z] = p;
  const x1 = x * Math.cos(yaw) - y * Math.sin(yaw);
  const y1 = x * Math.sin(yaw) + y * Math.cos(yaw);
  const y2 = y1 * Math.cos(pitch) - z * Math.sin(pitch);
  const z2 = y1 * Math.sin(pitch) + z * Math.cos(pitch);
  const persp = 4.2 / (4.2 - y2 * 0.45);
  return [cx + x1 * scale * persp, cy - z2 * scale * persp, y2];
}

function drawPoly() {
  const canvas = document.getElementById('poly-canvas');
  if (!canvas) return;
  const ctx = canvas.getContext('2d');
  const W = canvas.width, H = canvas.height, cx = W / 2, cy = H / 2, sc = 92;
  ctx.clearRect(0, 0, W, H);
  const poly = POLYTOPES[curIdx];
  const mean = [0, 1, 2].map(k => poly.pts.reduce((s, p) => s + p[k], 0) / poly.pts.length);
  const centered = poly.pts.map(p => [p[0] - mean[0], p[1] - mean[1], p[2] - mean[2]]);

  // Draw coordinate axes
  const o = project([-mean[0], -mean[1], -mean[2]], cx, cy, sc);
  [[1.3,0,0,'e₁'],[0,1.3,0,'e₂'],[0,0,1.3,'e₃']].forEach(([ax,ay,az,lbl]) => {
    const q = project([ax - mean[0], ay - mean[1], az - mean[2]], cx, cy, sc);
    ctx.strokeStyle = '#cbd5e1'; ctx.lineWidth = 1;
    ctx.beginPath(); ctx.moveTo(o[0], o[1]); ctx.lineTo(q[0], q[1]); ctx.stroke();
    ctx.fillStyle = '#64748b'; ctx.font = '11px ui-monospace, monospace';
    ctx.fillText(lbl, q[0] + 3, q[1]);
  });

  const proj = centered.map(p => project(p, cx, cy, sc));
  // Fill faces (all triples)
  ctx.fillStyle = poly.family === 'd0' ? 'rgba(30,58,95,0.16)' : 'rgba(39,103,73,0.16)';
  for (let i = 0; i < proj.length; i++)
    for (let j = i + 1; j < proj.length; j++)
      for (let k = j + 1; k < proj.length; k++) {
        ctx.beginPath(); ctx.moveTo(proj[i][0], proj[i][1]);
        ctx.lineTo(proj[j][0], proj[j][1]); ctx.lineTo(proj[k][0], proj[k][1]);
        ctx.closePath(); ctx.fill();
      }
  // Edges
  ctx.strokeStyle = poly.family === 'd0' ? '#1e3a5f' : '#276749';
  ctx.lineWidth = 2;
  for (let i = 0; i < proj.length; i++)
    for (let j = i + 1; j < proj.length; j++) {
      ctx.beginPath(); ctx.moveTo(proj[i][0], proj[i][1]); ctx.lineTo(proj[j][0], proj[j][1]); ctx.stroke();
    }
  // Vertices
  proj.forEach((q, idx) => {
    ctx.fillStyle = poly.family === 'd0' ? '#1e3a5f' : '#276749';
    ctx.beginPath(); ctx.arc(q[0], q[1], 4.5, 0, Math.PI * 2); ctx.fill();
    ctx.fillStyle = '#111'; ctx.font = '11px ui-monospace, monospace';
    ctx.fillText(`(${poly.pts[idx].join(',')})`, q[0] + 6, q[1] - 4);
  });
  document.getElementById('poly-meta').innerHTML =
    `<strong>${poly.label}</strong><br>Vertices: ${poly.pts.map(p => `(${p.join(',')})`).join(', ')}<br>${poly.note}`;
}

const OBS_CASES = [
  {
    label: 'Finite-Field Obstruction',
    pills: [['Local Uniqueness', true], ['Global Gauge Rigidity', false], ['Tetrahedron Eq.', false]],
    body: '<strong>Over 𝔽₂ / 𝔽₃ (<code>OP4FiniteFields</code>):</strong> Explicit Lax triples satisfy unique local refactorization on every triple, yet fail to extend to a global gauge-rigid tetrahedron map. Proves local uniqueness alone cannot force the tetrahedron equation without characteristic-zero / algebraic-closure hypotheses.'
  },
  {
    label: 'Two-Sided Counterexample',
    pills: [['Local Uniqueness', true], ['One-Sided Gauge', false], ['Two-Sided Obstruction', true]],
    body: '<strong>Two-sided non-rigid family (<code>TGL2Finite/TwoSided</code>, <code>SGaugeN4</code>):</strong> Even when refactorization is locally unique and invertible, coupled left/right gauge symmetries can slip past one-sided rigidity and break higher-simplex compatibility.'
  },
  {
    label: 'Char-0 Birational Rigidity',
    pills: [['Local Uniqueness', true], ['Vasconcelos + π₁ᵉᵗ(𝔸ⁿ)=1', true], ['Unit-MV Polytopes', true]],
    body: '<strong>Over algebraically closed char-0 fields (<code>TetrahedronColDirEtale</code>, <code>TetrahedronPolytopes</code>):</strong> Finite formally étale endomorphisms of 𝔸ⁿ are bijective (π₁ᵉᵗ = 1), forcing birational rigidity and restricting Newton polytopes to the 4 <code>d0</code> and 4 <code>b0</code> unit-mixed-volume orbits (e.g. Hirota / Bazhanov–Sergeev electric maps).'
  }
];

function highlightLean() {
  document.querySelectorAll('pre.lean-stmt code').forEach(el => {
    let s = el.textContent.replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;');
    s = s.replace(/\b(theorem|def|abbrev|structure|inductive|namespace|end|where|by|fun|let|in|if|then|else|match|with|∀|∃)\b/g, '<span class="lk">$1</span>');
    s = s.replace(/\b(MvPolynomial|Fin|Prop|Type|Set|Nat|ℕ|ℝ|ℤ|Field|IsAlgClosed|CharZero|CommRing|IsDomain|Algebra|IsScalarTower|Module|Function|R3)\b/g, '<span class="lt">$1</span>');
    s = s.replace(/(¬|∧|∨|↔|→|↦|≤|≥|≠)/g, '<span class="ls">$1</span>');
    el.innerHTML = s;
  });
}

function renderObs(idx) {
  const c = OBS_CASES[idx];
  document.getElementById('obs-pills').innerHTML = c.pills
    .map(([name, ok]) => `<span class="pill ${ok ? 'ok' : 'no'}">${ok ? '✓' : '✗'} ${name}</span>`).join('');
  document.getElementById('obs-body').innerHTML = c.body;
}

window.addEventListener('DOMContentLoaded', () => {
  highlightLean();
  const btns = document.getElementById('poly-buttons');
  POLYTOPES.forEach((p, idx) => {
    const b = document.createElement('button');
    b.textContent = p.id;
    if (idx === 0) b.className = 'active';
    b.onclick = () => {
      curIdx = idx;
      btns.querySelectorAll('button').forEach((x, k) => x.classList.toggle('active', k === idx));
      drawPoly();
    };
    btns.appendChild(b);
  });
  const canvas = document.getElementById('poly-canvas');
  canvas.addEventListener('pointerdown', e => { dragging = true; lx = e.clientX; ly = e.clientY; });
  window.addEventListener('pointerup', () => { dragging = false; });
  window.addEventListener('pointermove', e => {
    if (!dragging) return;
    yaw += (e.clientX - lx) * 0.01; pitch += (e.clientY - ly) * 0.01;
    lx = e.clientX; ly = e.clientY; drawPoly();
  });
  drawPoly();

  const obtns = document.getElementById('obs-buttons');
  OBS_CASES.forEach((c, idx) => {
    const b = document.createElement('button');
    b.textContent = c.label;
    if (idx === 0) b.className = 'active';
    b.onclick = () => {
      obtns.querySelectorAll('button').forEach((x, k) => x.classList.toggle('active', k === idx));
      renderObs(idx);
    };
    obtns.appendChild(b);
  });
  renderObs(0);
});
