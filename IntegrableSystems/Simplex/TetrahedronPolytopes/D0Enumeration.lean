module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.Enumeration
public import IntegrableSystems.Simplex.TetrahedronPolytopes.D0Data

@[expose] public section

namespace IntegrableSystems.Simplex.TetrahedronPolytopes

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem d0_enumeration_checked : EnumerationChecked d0Lines d0Candidates := by decide

end IntegrableSystems.Simplex.TetrahedronPolytopes
