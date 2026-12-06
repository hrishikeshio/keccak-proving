import ClosureCore

namespace ChiCoverage

set_option Elab.async false
set_option maxRecDepth 32768

set_option maxHeartbeats 0 in
theorem checked12 : checkBlock 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem checked13 : checkBlock 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem checked14 : checkBlock 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem checked15 : checkBlock 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem checked16 : checkBlock 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem checked17 : checkBlock 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem checked18 : checkBlock 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem checked19 : checkBlock 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem checked20 : checkBlock 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem checked21 : checkBlock 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem checked22 : checkBlock 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem checked23 : checkBlock 23 = true := by decide +kernel

end ChiCoverage
