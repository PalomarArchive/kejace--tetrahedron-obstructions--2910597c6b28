# Local Uniqueness Is Not Enough: Gauge Rigidity and the Tetrahedron Equation

Standalone Lean 4 formalization & manuscript package exported from `ddg` at commit `81c81e4d3` (`pre-prune-4.35` lineage).

- **Modules:** 630 Lean 4 files (287,617 LOC, zero missing local imports)
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Paper:** see `paper/`

## Module breakdown
- `IntegrableSystems/Simplex/`: 568 modules
- `IntegrableSystems/Classification/`: 38 modules
- `IntegrableSystems/Variational/`: 12 modules
- `IntegrableSystems/Geometry/`: 4 modules
- `IntegrableSystems/Algebra/`: 3 modules
- `IntegrableSystems/Cube/`: 3 modules
- `IntegrableSystems/Polygon/`: 2 modules

## Build & verify
```bash
lake exe cache get
lake build TetrahedronRefactorization
```

### Flagship targets
- `lake build IntegrableSystems.Simplex.TetrahedronLinearization`
- `lake build IntegrableSystems.Simplex.TetrahedronPolytopes`
- `lake build IntegrableSystems.Simplex.TetrahedronQuotient4DPolytopes`
- `lake build IntegrableSystems.Simplex.TetrahedronColDirAffine`
- `lake build IntegrableSystems.Simplex.TetrahedronColDirEtale`
