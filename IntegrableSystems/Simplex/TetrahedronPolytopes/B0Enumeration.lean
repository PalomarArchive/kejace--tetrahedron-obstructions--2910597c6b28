import IntegrableSystems.Simplex.TetrahedronPolytopes.Enumeration
import IntegrableSystems.Simplex.TetrahedronPolytopes.B0Data

namespace IntegrableSystems.Simplex.TetrahedronPolytopes

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem b0_enumeration_checked : EnumerationChecked b0Lines b0Candidates := by decide

end IntegrableSystems.Simplex.TetrahedronPolytopes
