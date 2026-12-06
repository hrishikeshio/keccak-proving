import ClosureCore

namespace ChiCoverage

set_option Elab.async false
set_option maxRecDepth 32768

set_option maxHeartbeats 0 in
theorem checked0 : checkBlock 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem checked1 : checkBlock 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem checked2 : checkBlock 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem checked3 : checkBlock 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem checked4 : checkBlock 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem checked5 : checkBlock 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem checked6 : checkBlock 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem checked7 : checkBlock 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem checked8 : checkBlock 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem checked9 : checkBlock 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem checked10 : checkBlock 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem checked11 : checkBlock 11 = true := by decide +kernel

end ChiCoverage
