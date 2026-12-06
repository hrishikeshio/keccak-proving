import Association
import Packed00
import Packed01
import Packed02
import Packed03
import Packed04
import Packed05
import Packed06
import Packed07
import Packed08
import Packed09
import Packed10
import Packed11
import Packed12
import Packed13
import Packed14
import Packed15
import Packed16
import Packed17
import Packed18
import Packed19
import Packed20
import Packed21
import Packed22
import Packed23
import Packed24
import Packed25
import Packed26
import Packed27
import Packed28
import Packed29
import Packed30
import Packed31

namespace ChiAllResults

open ChiReadoutUpper (catalogue)

def block00 : List (Option Entry) := [
  none,
  none,
  none,
  none,
  none,
  some ⟨0x00000021, ChiPacked.row_00000021, ChiPacked.row_00000021_passed⟩,
  none,
  some ⟨0x00000081, ChiPacked.row_00000081, ChiPacked.row_00000081_passed⟩,
  none,
  some ⟨0x00000201, ChiPacked.row_00000201, ChiPacked.row_00000201_passed⟩,
  some ⟨0x00000401, ChiPacked.row_00000401, ChiPacked.row_00000401_passed⟩,
  some ⟨0x00000801, ChiPacked.row_00000801, ChiPacked.row_00000801_passed⟩
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block00Passed : associationCheck ((catalogue.drop 0).take 12) block00 = true := by decide +kernel

def block01 : List (Option Entry) := [
  none,
  some ⟨0x00002001, ChiPacked.row_00002001, ChiPacked.row_00002001_passed⟩,
  some ⟨0x00004001, ChiPacked.row_00004001, ChiPacked.row_00004001_passed⟩,
  some ⟨0x00008001, ChiPacked.row_00008001, ChiPacked.row_00008001_passed⟩,
  none,
  none,
  some ⟨0x00040001, ChiPacked.row_00040001, ChiPacked.row_00040001_passed⟩,
  some ⟨0x00080001, ChiPacked.row_00080001, ChiPacked.row_00080001_passed⟩,
  some ⟨0x00100001, ChiPacked.row_00100001, ChiPacked.row_00100001_passed⟩,
  some ⟨0x00200001, ChiPacked.row_00200001, ChiPacked.row_00200001_passed⟩,
  some ⟨0x00400001, ChiPacked.row_00400001, ChiPacked.row_00400001_passed⟩,
  some ⟨0x00800001, ChiPacked.row_00800001, ChiPacked.row_00800001_passed⟩
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block01Passed : associationCheck ((catalogue.drop 12).take 12) block01 = true := by decide +kernel

def block02 : List (Option Entry) := [
  none,
  some ⟨0x02000001, ChiPacked.row_02000001, ChiPacked.row_02000001_passed⟩,
  some ⟨0x04000001, ChiPacked.row_04000001, ChiPacked.row_04000001_passed⟩,
  some ⟨0x08000001, ChiPacked.row_08000001, ChiPacked.row_08000001_passed⟩,
  some ⟨0x10000001, ChiPacked.row_10000001, ChiPacked.row_10000001_passed⟩,
  some ⟨0x20000001, ChiPacked.row_20000001, ChiPacked.row_20000001_passed⟩,
  some ⟨0x40000001, ChiPacked.row_40000001, ChiPacked.row_40000001_passed⟩,
  some ⟨0x80000001, ChiPacked.row_80000001, ChiPacked.row_80000001_passed⟩,
  none,
  none,
  none,
  none
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block02Passed : associationCheck ((catalogue.drop 24).take 12) block02 = true := by decide +kernel

def block03 : List (Option Entry) := [
  none,
  some ⟨0x000000a5, ChiPacked.row_000000a5, ChiPacked.row_000000a5_passed⟩,
  none,
  none,
  none,
  some ⟨0x00000609, ChiPacked.row_00000609, ChiPacked.row_00000609_passed⟩,
  none,
  some ⟨0x00000a05, ChiPacked.row_00000a05, ChiPacked.row_00000a05_passed⟩,
  some ⟨0x00000c03, ChiPacked.row_00000c03, ChiPacked.row_00000c03_passed⟩,
  none,
  some ⟨0x00001221, ChiPacked.row_00001221, ChiPacked.row_00001221_passed⟩,
  none
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block03Passed : associationCheck ((catalogue.drop 36).take 12) block03 = true := by decide +kernel

def block04 : List (Option Entry) := [
  some ⟨0x00001881, ChiPacked.row_00001881, ChiPacked.row_00001881_passed⟩,
  some ⟨0x00002121, ChiPacked.row_00002121, ChiPacked.row_00002121_passed⟩,
  some ⟨0x00002211, ChiPacked.row_00002211, ChiPacked.row_00002211_passed⟩,
  some ⟨0x00002481, ChiPacked.row_00002481, ChiPacked.row_00002481_passed⟩,
  some ⟨0x00002841, ChiPacked.row_00002841, ChiPacked.row_00002841_passed⟩,
  none,
  none,
  some ⟨0x00004281, ChiPacked.row_00004281, ChiPacked.row_00004281_passed⟩,
  some ⟨0x00004411, ChiPacked.row_00004411, ChiPacked.row_00004411_passed⟩,
  some ⟨0x00004821, ChiPacked.row_00004821, ChiPacked.row_00004821_passed⟩,
  none,
  some ⟨0x00006009, ChiPacked.row_00006009, ChiPacked.row_00006009_passed⟩
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block04Passed : associationCheck ((catalogue.drop 48).take 12) block04 = true := by decide +kernel

def block05 : List (Option Entry) := [
  some ⟨0x00008181, ChiPacked.row_00008181, ChiPacked.row_00008181_passed⟩,
  some ⟨0x00008241, ChiPacked.row_00008241, ChiPacked.row_00008241_passed⟩,
  some ⟨0x00008421, ChiPacked.row_00008421, ChiPacked.row_00008421_passed⟩,
  some ⟨0x00008811, ChiPacked.row_00008811, ChiPacked.row_00008811_passed⟩,
  none,
  some ⟨0x0000a005, ChiPacked.row_0000a005, ChiPacked.row_0000a005_passed⟩,
  some ⟨0x0000c003, ChiPacked.row_0000c003, ChiPacked.row_0000c003_passed⟩,
  none,
  none,
  none,
  none,
  none
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block05Passed : associationCheck ((catalogue.drop 60).take 12) block05 = true := by decide +kernel

def block06 : List (Option Entry) := [
  some ⟨0x000c0003, ChiPacked.row_000c0003, ChiPacked.row_000c0003_passed⟩,
  none,
  some ⟨0x00120021, ChiPacked.row_00120021, ChiPacked.row_00120021_passed⟩,
  some ⟨0x00140041, ChiPacked.row_00140041, ChiPacked.row_00140041_passed⟩,
  some ⟨0x00180081, ChiPacked.row_00180081, ChiPacked.row_00180081_passed⟩,
  some ⟨0x00210021, ChiPacked.row_00210021, ChiPacked.row_00210021_passed⟩,
  none,
  some ⟨0x00240081, ChiPacked.row_00240081, ChiPacked.row_00240081_passed⟩,
  some ⟨0x00280041, ChiPacked.row_00280041, ChiPacked.row_00280041_passed⟩,
  some ⟨0x00300003, ChiPacked.row_00300003, ChiPacked.row_00300003_passed⟩,
  none,
  some ⟨0x00420081, ChiPacked.row_00420081, ChiPacked.row_00420081_passed⟩
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block06Passed : associationCheck ((catalogue.drop 72).take 12) block06 = true := by decide +kernel

def block07 : List (Option Entry) := [
  some ⟨0x00440011, ChiPacked.row_00440011, ChiPacked.row_00440011_passed⟩,
  some ⟨0x00480021, ChiPacked.row_00480021, ChiPacked.row_00480021_passed⟩,
  some ⟨0x00500005, ChiPacked.row_00500005, ChiPacked.row_00500005_passed⟩,
  some ⟨0x00600009, ChiPacked.row_00600009, ChiPacked.row_00600009_passed⟩,
  some ⟨0x00810081, ChiPacked.row_00810081, ChiPacked.row_00810081_passed⟩,
  none,
  some ⟨0x00840021, ChiPacked.row_00840021, ChiPacked.row_00840021_passed⟩,
  some ⟨0x00880011, ChiPacked.row_00880011, ChiPacked.row_00880011_passed⟩,
  some ⟨0x00900009, ChiPacked.row_00900009, ChiPacked.row_00900009_passed⟩,
  some ⟨0x00a00005, ChiPacked.row_00a00005, ChiPacked.row_00a00005_passed⟩,
  some ⟨0x00c00003, ChiPacked.row_00c00003, ChiPacked.row_00c00003_passed⟩,
  none
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block07Passed : associationCheck ((catalogue.drop 84).take 12) block07 = true := by decide +kernel

def block08 : List (Option Entry) := [
  none,
  some ⟨0x01040401, ChiPacked.row_01040401, ChiPacked.row_01040401_passed⟩,
  some ⟨0x01080801, ChiPacked.row_01080801, ChiPacked.row_01080801_passed⟩,
  none,
  some ⟨0x01202001, ChiPacked.row_01202001, ChiPacked.row_01202001_passed⟩,
  some ⟨0x01404001, ChiPacked.row_01404001, ChiPacked.row_01404001_passed⟩,
  some ⟨0x01808001, ChiPacked.row_01808001, ChiPacked.row_01808001_passed⟩,
  some ⟨0x02010201, ChiPacked.row_02010201, ChiPacked.row_02010201_passed⟩,
  none,
  some ⟨0x02040801, ChiPacked.row_02040801, ChiPacked.row_02040801_passed⟩,
  some ⟨0x02080401, ChiPacked.row_02080401, ChiPacked.row_02080401_passed⟩,
  some ⟨0x02102001, ChiPacked.row_02102001, ChiPacked.row_02102001_passed⟩
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block08Passed : associationCheck ((catalogue.drop 96).take 12) block08 = true := by decide +kernel

def block09 : List (Option Entry) := [
  some ⟨0x02201001, ChiPacked.row_02201001, ChiPacked.row_02201001_passed⟩,
  some ⟨0x02408001, ChiPacked.row_02408001, ChiPacked.row_02408001_passed⟩,
  some ⟨0x02804001, ChiPacked.row_02804001, ChiPacked.row_02804001_passed⟩,
  none,
  some ⟨0x04010401, ChiPacked.row_04010401, ChiPacked.row_04010401_passed⟩,
  some ⟨0x04020801, ChiPacked.row_04020801, ChiPacked.row_04020801_passed⟩,
  some ⟨0x04040101, ChiPacked.row_04040101, ChiPacked.row_04040101_passed⟩,
  some ⟨0x04080201, ChiPacked.row_04080201, ChiPacked.row_04080201_passed⟩,
  some ⟨0x04104001, ChiPacked.row_04104001, ChiPacked.row_04104001_passed⟩,
  some ⟨0x04208001, ChiPacked.row_04208001, ChiPacked.row_04208001_passed⟩,
  some ⟨0x04401001, ChiPacked.row_04401001, ChiPacked.row_04401001_passed⟩,
  some ⟨0x04802001, ChiPacked.row_04802001, ChiPacked.row_04802001_passed⟩
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block09Passed : associationCheck ((catalogue.drop 108).take 12) block09 = true := by decide +kernel

def block10 : List (Option Entry) := [
  none,
  some ⟨0x06000009, ChiPacked.row_06000009, ChiPacked.row_06000009_passed⟩,
  some ⟨0x08010801, ChiPacked.row_08010801, ChiPacked.row_08010801_passed⟩,
  some ⟨0x08020401, ChiPacked.row_08020401, ChiPacked.row_08020401_passed⟩,
  some ⟨0x08040201, ChiPacked.row_08040201, ChiPacked.row_08040201_passed⟩,
  some ⟨0x08080101, ChiPacked.row_08080101, ChiPacked.row_08080101_passed⟩,
  some ⟨0x08108001, ChiPacked.row_08108001, ChiPacked.row_08108001_passed⟩,
  some ⟨0x08204001, ChiPacked.row_08204001, ChiPacked.row_08204001_passed⟩,
  some ⟨0x08402001, ChiPacked.row_08402001, ChiPacked.row_08402001_passed⟩,
  some ⟨0x08801001, ChiPacked.row_08801001, ChiPacked.row_08801001_passed⟩,
  none,
  some ⟨0x0a000005, ChiPacked.row_0a000005, ChiPacked.row_0a000005_passed⟩
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block10Passed : associationCheck ((catalogue.drop 120).take 12) block10 = true := by decide +kernel

def block11 : List (Option Entry) := [
  some ⟨0x0c000003, ChiPacked.row_0c000003, ChiPacked.row_0c000003_passed⟩,
  none,
  some ⟨0x10022001, ChiPacked.row_10022001, ChiPacked.row_10022001_passed⟩,
  some ⟨0x10044001, ChiPacked.row_10044001, ChiPacked.row_10044001_passed⟩,
  some ⟨0x10088001, ChiPacked.row_10088001, ChiPacked.row_10088001_passed⟩,
  some ⟨0x10100101, ChiPacked.row_10100101, ChiPacked.row_10100101_passed⟩,
  some ⟨0x10200201, ChiPacked.row_10200201, ChiPacked.row_10200201_passed⟩,
  some ⟨0x10400401, ChiPacked.row_10400401, ChiPacked.row_10400401_passed⟩,
  some ⟨0x10800801, ChiPacked.row_10800801, ChiPacked.row_10800801_passed⟩,
  none,
  some ⟨0x12000021, ChiPacked.row_12000021, ChiPacked.row_12000021_passed⟩,
  some ⟨0x14000041, ChiPacked.row_14000041, ChiPacked.row_14000041_passed⟩
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block11Passed : associationCheck ((catalogue.drop 132).take 12) block11 = true := by decide +kernel

def block12 : List (Option Entry) := [
  some ⟨0x18000081, ChiPacked.row_18000081, ChiPacked.row_18000081_passed⟩,
  some ⟨0x20012001, ChiPacked.row_20012001, ChiPacked.row_20012001_passed⟩,
  none,
  some ⟨0x20048001, ChiPacked.row_20048001, ChiPacked.row_20048001_passed⟩,
  some ⟨0x20084001, ChiPacked.row_20084001, ChiPacked.row_20084001_passed⟩,
  some ⟨0x20100201, ChiPacked.row_20100201, ChiPacked.row_20100201_passed⟩,
  some ⟨0x20200101, ChiPacked.row_20200101, ChiPacked.row_20200101_passed⟩,
  some ⟨0x20400801, ChiPacked.row_20400801, ChiPacked.row_20400801_passed⟩,
  some ⟨0x20800401, ChiPacked.row_20800401, ChiPacked.row_20800401_passed⟩,
  some ⟨0x21000021, ChiPacked.row_21000021, ChiPacked.row_21000021_passed⟩,
  some ⟨0x22000011, ChiPacked.row_22000011, ChiPacked.row_22000011_passed⟩,
  some ⟨0x24000081, ChiPacked.row_24000081, ChiPacked.row_24000081_passed⟩
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block12Passed : associationCheck ((catalogue.drop 144).take 12) block12 = true := by decide +kernel

def block13 : List (Option Entry) := [
  some ⟨0x28000041, ChiPacked.row_28000041, ChiPacked.row_28000041_passed⟩,
  some ⟨0x30000003, ChiPacked.row_30000003, ChiPacked.row_30000003_passed⟩,
  some ⟨0x40014001, ChiPacked.row_40014001, ChiPacked.row_40014001_passed⟩,
  some ⟨0x40028001, ChiPacked.row_40028001, ChiPacked.row_40028001_passed⟩,
  some ⟨0x40041001, ChiPacked.row_40041001, ChiPacked.row_40041001_passed⟩,
  some ⟨0x40082001, ChiPacked.row_40082001, ChiPacked.row_40082001_passed⟩,
  some ⟨0x40100401, ChiPacked.row_40100401, ChiPacked.row_40100401_passed⟩,
  some ⟨0x40200801, ChiPacked.row_40200801, ChiPacked.row_40200801_passed⟩,
  some ⟨0x40400101, ChiPacked.row_40400101, ChiPacked.row_40400101_passed⟩,
  some ⟨0x40800201, ChiPacked.row_40800201, ChiPacked.row_40800201_passed⟩,
  none,
  some ⟨0x42000081, ChiPacked.row_42000081, ChiPacked.row_42000081_passed⟩
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block13Passed : associationCheck ((catalogue.drop 156).take 12) block13 = true := by decide +kernel

def block14 : List (Option Entry) := [
  some ⟨0x44000011, ChiPacked.row_44000011, ChiPacked.row_44000011_passed⟩,
  some ⟨0x48000021, ChiPacked.row_48000021, ChiPacked.row_48000021_passed⟩,
  some ⟨0x50000005, ChiPacked.row_50000005, ChiPacked.row_50000005_passed⟩,
  some ⟨0x60000009, ChiPacked.row_60000009, ChiPacked.row_60000009_passed⟩,
  some ⟨0x80018001, ChiPacked.row_80018001, ChiPacked.row_80018001_passed⟩,
  some ⟨0x80024001, ChiPacked.row_80024001, ChiPacked.row_80024001_passed⟩,
  some ⟨0x80042001, ChiPacked.row_80042001, ChiPacked.row_80042001_passed⟩,
  some ⟨0x80081001, ChiPacked.row_80081001, ChiPacked.row_80081001_passed⟩,
  some ⟨0x80100801, ChiPacked.row_80100801, ChiPacked.row_80100801_passed⟩,
  some ⟨0x80200401, ChiPacked.row_80200401, ChiPacked.row_80200401_passed⟩,
  some ⟨0x80400201, ChiPacked.row_80400201, ChiPacked.row_80400201_passed⟩,
  some ⟨0x80800101, ChiPacked.row_80800101, ChiPacked.row_80800101_passed⟩
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block14Passed : associationCheck ((catalogue.drop 168).take 12) block14 = true := by decide +kernel

def block15 : List (Option Entry) := [
  some ⟨0x81000081, ChiPacked.row_81000081, ChiPacked.row_81000081_passed⟩,
  some ⟨0x82000041, ChiPacked.row_82000041, ChiPacked.row_82000041_passed⟩,
  some ⟨0x84000021, ChiPacked.row_84000021, ChiPacked.row_84000021_passed⟩,
  some ⟨0x88000011, ChiPacked.row_88000011, ChiPacked.row_88000011_passed⟩,
  some ⟨0x90000009, ChiPacked.row_90000009, ChiPacked.row_90000009_passed⟩,
  some ⟨0xa0000005, ChiPacked.row_a0000005, ChiPacked.row_a0000005_passed⟩,
  some ⟨0xc0000003, ChiPacked.row_c0000003, ChiPacked.row_c0000003_passed⟩,
  none,
  none,
  none,
  none,
  none
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block15Passed : associationCheck ((catalogue.drop 180).take 12) block15 = true := by decide +kernel

def block16 : List (Option Entry) := [
  some ⟨0x00005aa5, ChiPacked.row_00005aa5, ChiPacked.row_00005aa5_passed⟩,
  some ⟨0x00006699, ChiPacked.row_00006699, ChiPacked.row_00006699_passed⟩,
  none,
  none,
  none,
  some ⟨0x0000a5a5, ChiPacked.row_0000a5a5, ChiPacked.row_0000a5a5_passed⟩,
  some ⟨0x0000aa55, ChiPacked.row_0000aa55, ChiPacked.row_0000aa55_passed⟩,
  none,
  some ⟨0x0000cc33, ChiPacked.row_0000cc33, ChiPacked.row_0000cc33_passed⟩,
  none,
  none,
  none
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block16Passed : associationCheck ((catalogue.drop 192).take 12) block16 = true := by decide +kernel

def block17 : List (Option Entry) := [
  some ⟨0x003c00c3, ChiPacked.row_003c00c3, ChiPacked.row_003c00c3_passed⟩,
  none,
  some ⟨0x005a00a5, ChiPacked.row_005a00a5, ChiPacked.row_005a00a5_passed⟩,
  none,
  none,
  none,
  none,
  some ⟨0x00a500a5, ChiPacked.row_00a500a5, ChiPacked.row_00a500a5_passed⟩,
  none,
  none,
  some ⟨0x00cc0033, ChiPacked.row_00cc0033, ChiPacked.row_00cc0033_passed⟩,
  some ⟨0x00f0000f, ChiPacked.row_00f0000f, ChiPacked.row_00f0000f_passed⟩
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block17Passed : associationCheck ((catalogue.drop 204).take 12) block17 = true := by decide +kernel

def block18 : List (Option Entry) := [
  none,
  some ⟨0x030c0c03, ChiPacked.row_030c0c03, ChiPacked.row_030c0c03_passed⟩,
  none,
  some ⟨0x03c0c003, ChiPacked.row_03c0c003, ChiPacked.row_03c0c003_passed⟩,
  none,
  none,
  none,
  some ⟨0x05a0a005, ChiPacked.row_05a0a005, ChiPacked.row_05a0a005_passed⟩,
  none,
  some ⟨0x06090609, ChiPacked.row_06090609, ChiPacked.row_06090609_passed⟩,
  some ⟨0x06609009, ChiPacked.row_06609009, ChiPacked.row_06609009_passed⟩,
  some ⟨0x06906009, ChiPacked.row_06906009, ChiPacked.row_06906009_passed⟩
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block18Passed : associationCheck ((catalogue.drop 216).take 12) block18 = true := by decide +kernel

def block19 : List (Option Entry) := [
  none,
  none,
  some ⟨0x09606009, ChiPacked.row_09606009, ChiPacked.row_09606009_passed⟩,
  none,
  some ⟨0x0a050a05, ChiPacked.row_0a050a05, ChiPacked.row_0a050a05_passed⟩,
  none,
  some ⟨0x0a50a005, ChiPacked.row_0a50a005, ChiPacked.row_0a50a005_passed⟩,
  some ⟨0x0aa05005, ChiPacked.row_0aa05005, ChiPacked.row_0aa05005_passed⟩,
  some ⟨0x0c030c03, ChiPacked.row_0c030c03, ChiPacked.row_0c030c03_passed⟩,
  some ⟨0x0c0c0303, ChiPacked.row_0c0c0303, ChiPacked.row_0c0c0303_passed⟩,
  some ⟨0x0c30c003, ChiPacked.row_0c30c003, ChiPacked.row_0c30c003_passed⟩,
  some ⟨0x0cc03003, ChiPacked.row_0cc03003, ChiPacked.row_0cc03003_passed⟩
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block19Passed : associationCheck ((catalogue.drop 228).take 12) block19 = true := by decide +kernel

def block20 : List (Option Entry) := [
  none,
  none,
  none,
  some ⟨0x11444411, ChiPacked.row_11444411, ChiPacked.row_11444411_passed⟩,
  some ⟨0x11888811, ChiPacked.row_11888811, ChiPacked.row_11888811_passed⟩,
  some ⟨0x12122121, ChiPacked.row_12122121, ChiPacked.row_12122121_passed⟩,
  some ⟨0x12211221, ChiPacked.row_12211221, ChiPacked.row_12211221_passed⟩,
  some ⟨0x12488421, ChiPacked.row_12488421, ChiPacked.row_12488421_passed⟩,
  some ⟨0x12844821, ChiPacked.row_12844821, ChiPacked.row_12844821_passed⟩,
  some ⟨0x14144141, ChiPacked.row_14144141, ChiPacked.row_14144141_passed⟩,
  some ⟨0x14288241, ChiPacked.row_14288241, ChiPacked.row_14288241_passed⟩,
  none
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block20Passed : associationCheck ((catalogue.drop 240).take 12) block20 = true := by decide +kernel

def block21 : List (Option Entry) := [
  some ⟨0x14822841, ChiPacked.row_14822841, ChiPacked.row_14822841_passed⟩,
  some ⟨0x18188181, ChiPacked.row_18188181, ChiPacked.row_18188181_passed⟩,
  some ⟨0x18244281, ChiPacked.row_18244281, ChiPacked.row_18244281_passed⟩,
  some ⟨0x18422481, ChiPacked.row_18422481, ChiPacked.row_18422481_passed⟩,
  some ⟨0x18811881, ChiPacked.row_18811881, ChiPacked.row_18811881_passed⟩,
  none,
  some ⟨0x21212121, ChiPacked.row_21212121, ChiPacked.row_21212121_passed⟩,
  some ⟨0x21484821, ChiPacked.row_21484821, ChiPacked.row_21484821_passed⟩,
  some ⟨0x21848421, ChiPacked.row_21848421, ChiPacked.row_21848421_passed⟩,
  some ⟨0x22112211, ChiPacked.row_22112211, ChiPacked.row_22112211_passed⟩,
  none,
  some ⟨0x22448811, ChiPacked.row_22448811, ChiPacked.row_22448811_passed⟩
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block21Passed : associationCheck ((catalogue.drop 252).take 12) block21 = true := by decide +kernel

def block22 : List (Option Entry) := [
  some ⟨0x22884411, ChiPacked.row_22884411, ChiPacked.row_22884411_passed⟩,
  some ⟨0x24184281, ChiPacked.row_24184281, ChiPacked.row_24184281_passed⟩,
  some ⟨0x24248181, ChiPacked.row_24248181, ChiPacked.row_24248181_passed⟩,
  some ⟨0x24421881, ChiPacked.row_24421881, ChiPacked.row_24421881_passed⟩,
  some ⟨0x24812481, ChiPacked.row_24812481, ChiPacked.row_24812481_passed⟩,
  some ⟨0x28148241, ChiPacked.row_28148241, ChiPacked.row_28148241_passed⟩,
  some ⟨0x28284141, ChiPacked.row_28284141, ChiPacked.row_28284141_passed⟩,
  some ⟨0x28412841, ChiPacked.row_28412841, ChiPacked.row_28412841_passed⟩,
  none,
  none,
  some ⟨0x300cc003, ChiPacked.row_300cc003, ChiPacked.row_300cc003_passed⟩,
  some ⟨0x30300303, ChiPacked.row_30300303, ChiPacked.row_30300303_passed⟩
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block22Passed : associationCheck ((catalogue.drop 264).take 12) block22 = true := by decide +kernel

def block23 : List (Option Entry) := [
  some ⟨0x30c00c03, ChiPacked.row_30c00c03, ChiPacked.row_30c00c03_passed⟩,
  none,
  some ⟨0x3c0000c3, ChiPacked.row_3c0000c3, ChiPacked.row_3c0000c3_passed⟩,
  none,
  some ⟨0x41282841, ChiPacked.row_41282841, ChiPacked.row_41282841_passed⟩,
  none,
  none,
  some ⟨0x42182481, ChiPacked.row_42182481, ChiPacked.row_42182481_passed⟩,
  some ⟨0x42241881, ChiPacked.row_42241881, ChiPacked.row_42241881_passed⟩,
  some ⟨0x42428181, ChiPacked.row_42428181, ChiPacked.row_42428181_passed⟩,
  some ⟨0x42814281, ChiPacked.row_42814281, ChiPacked.row_42814281_passed⟩,
  some ⟨0x44114411, ChiPacked.row_44114411, ChiPacked.row_44114411_passed⟩
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block23Passed : associationCheck ((catalogue.drop 276).take 12) block23 = true := by decide +kernel

def block24 : List (Option Entry) := [
  some ⟨0x44228811, ChiPacked.row_44228811, ChiPacked.row_44228811_passed⟩,
  some ⟨0x44441111, ChiPacked.row_44441111, ChiPacked.row_44441111_passed⟩,
  some ⟨0x44882211, ChiPacked.row_44882211, ChiPacked.row_44882211_passed⟩,
  some ⟨0x48128421, ChiPacked.row_48128421, ChiPacked.row_48128421_passed⟩,
  some ⟨0x48214821, ChiPacked.row_48214821, ChiPacked.row_48214821_passed⟩,
  some ⟨0x48482121, ChiPacked.row_48482121, ChiPacked.row_48482121_passed⟩,
  some ⟨0x48841221, ChiPacked.row_48841221, ChiPacked.row_48841221_passed⟩,
  none,
  some ⟨0x500aa005, ChiPacked.row_500aa005, ChiPacked.row_500aa005_passed⟩,
  some ⟨0x50500505, ChiPacked.row_50500505, ChiPacked.row_50500505_passed⟩,
  some ⟨0x50a00a05, ChiPacked.row_50a00a05, ChiPacked.row_50a00a05_passed⟩,
  none
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block24Passed : associationCheck ((catalogue.drop 288).take 12) block24 = true := by decide +kernel

def block25 : List (Option Entry) := [
  some ⟨0x5a0000a5, ChiPacked.row_5a0000a5, ChiPacked.row_5a0000a5_passed⟩,
  none,
  some ⟨0x60096009, ChiPacked.row_60096009, ChiPacked.row_60096009_passed⟩,
  some ⟨0x60600909, ChiPacked.row_60600909, ChiPacked.row_60600909_passed⟩,
  some ⟨0x60900609, ChiPacked.row_60900609, ChiPacked.row_60900609_passed⟩,
  some ⟨0x66000099, ChiPacked.row_66000099, ChiPacked.row_66000099_passed⟩,
  none,
  some ⟨0x81181881, ChiPacked.row_81181881, ChiPacked.row_81181881_passed⟩,
  some ⟨0x81242481, ChiPacked.row_81242481, ChiPacked.row_81242481_passed⟩,
  some ⟨0x81424281, ChiPacked.row_81424281, ChiPacked.row_81424281_passed⟩,
  some ⟨0x81818181, ChiPacked.row_81818181, ChiPacked.row_81818181_passed⟩,
  some ⟨0x82142841, ChiPacked.row_82142841, ChiPacked.row_82142841_passed⟩
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block25Passed : associationCheck ((catalogue.drop 300).take 12) block25 = true := by decide +kernel

def block26 : List (Option Entry) := [
  some ⟨0x82281441, ChiPacked.row_82281441, ChiPacked.row_82281441_passed⟩,
  some ⟨0x82418241, ChiPacked.row_82418241, ChiPacked.row_82418241_passed⟩,
  none,
  some ⟨0x84124821, ChiPacked.row_84124821, ChiPacked.row_84124821_passed⟩,
  some ⟨0x84218421, ChiPacked.row_84218421, ChiPacked.row_84218421_passed⟩,
  some ⟨0x84481221, ChiPacked.row_84481221, ChiPacked.row_84481221_passed⟩,
  some ⟨0x84842121, ChiPacked.row_84842121, ChiPacked.row_84842121_passed⟩,
  some ⟨0x88118811, ChiPacked.row_88118811, ChiPacked.row_88118811_passed⟩,
  some ⟨0x88224411, ChiPacked.row_88224411, ChiPacked.row_88224411_passed⟩,
  some ⟨0x88442211, ChiPacked.row_88442211, ChiPacked.row_88442211_passed⟩,
  some ⟨0x88881111, ChiPacked.row_88881111, ChiPacked.row_88881111_passed⟩,
  some ⟨0x90066009, ChiPacked.row_90066009, ChiPacked.row_90066009_passed⟩
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block26Passed : associationCheck ((catalogue.drop 312).take 12) block26 = true := by decide +kernel

def block27 : List (Option Entry) := [
  none,
  some ⟨0x90600609, ChiPacked.row_90600609, ChiPacked.row_90600609_passed⟩,
  some ⟨0x90900909, ChiPacked.row_90900909, ChiPacked.row_90900909_passed⟩,
  some ⟨0x96000069, ChiPacked.row_96000069, ChiPacked.row_96000069_passed⟩,
  none,
  some ⟨0xa005a005, ChiPacked.row_a005a005, ChiPacked.row_a005a005_passed⟩,
  none,
  some ⟨0xa0500a05, ChiPacked.row_a0500a05, ChiPacked.row_a0500a05_passed⟩,
  some ⟨0xa0a00505, ChiPacked.row_a0a00505, ChiPacked.row_a0a00505_passed⟩,
  some ⟨0xa50000a5, ChiPacked.row_a50000a5, ChiPacked.row_a50000a5_passed⟩,
  some ⟨0xaa000055, ChiPacked.row_aa000055, ChiPacked.row_aa000055_passed⟩,
  some ⟨0xc003c003, ChiPacked.row_c003c003, ChiPacked.row_c003c003_passed⟩
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block27Passed : associationCheck ((catalogue.drop 324).take 12) block27 = true := by decide +kernel

def block28 : List (Option Entry) := [
  some ⟨0xc00c3003, ChiPacked.row_c00c3003, ChiPacked.row_c00c3003_passed⟩,
  some ⟨0xc0300c03, ChiPacked.row_c0300c03, ChiPacked.row_c0300c03_passed⟩,
  some ⟨0xc0c00303, ChiPacked.row_c0c00303, ChiPacked.row_c0c00303_passed⟩,
  none,
  some ⟨0xcc000033, ChiPacked.row_cc000033, ChiPacked.row_cc000033_passed⟩,
  some ⟨0xf000000f, ChiPacked.row_f000000f, ChiPacked.row_f000000f_passed⟩,
  none,
  none,
  none,
  none,
  none,
  some ⟨0x33cccc33, ChiPacked.row_33cccc33, ChiPacked.row_33cccc33_passed⟩
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block28Passed : associationCheck ((catalogue.drop 336).take 12) block28 = true := by decide +kernel

def block29 : List (Option Entry) := [
  some ⟨0x3c3cc3c3, ChiPacked.row_3c3cc3c3, ChiPacked.row_3c3cc3c3_passed⟩,
  none,
  none,
  none,
  some ⟨0x5a5aa5a5, ChiPacked.row_5a5aa5a5, ChiPacked.row_5a5aa5a5_passed⟩,
  some ⟨0x5aa55aa5, ChiPacked.row_5aa55aa5, ChiPacked.row_5aa55aa5_passed⟩,
  none,
  some ⟨0x66996699, ChiPacked.row_66996699, ChiPacked.row_66996699_passed⟩,
  none,
  none,
  none,
  none
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block29Passed : associationCheck ((catalogue.drop 348).take 12) block29 = true := by decide +kernel

def block30 : List (Option Entry) := [
  none,
  none,
  none,
  some ⟨0xa5a5a5a5, ChiPacked.row_a5a5a5a5, ChiPacked.row_a5a5a5a5_passed⟩,
  some ⟨0xaa55aa55, ChiPacked.row_aa55aa55, ChiPacked.row_aa55aa55_passed⟩,
  none,
  none,
  none,
  some ⟨0xcc33cc33, ChiPacked.row_cc33cc33, ChiPacked.row_cc33cc33_passed⟩,
  some ⟨0xcccc3333, ChiPacked.row_cccc3333, ChiPacked.row_cccc3333_passed⟩,
  none,
  some ⟨0xf0f00f0f, ChiPacked.row_f0f00f0f, ChiPacked.row_f0f00f0f_passed⟩
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block30Passed : associationCheck ((catalogue.drop 360).take 12) block30 = true := by decide +kernel

def block31 : List (Option Entry) := [
  none,
  none
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem block31Passed : associationCheck ((catalogue.drop 372).take 2) block31 = true := by decide +kernel

def reductions : List (Option Entry) :=
  block00 ++ block01 ++ block02 ++ block03 ++ block04 ++ block05 ++ block06 ++ block07 ++ block08 ++ block09 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ []

set_option maxRecDepth 65536 in
theorem checkedAssociation : associationCheck catalogue reductions = true := by
  change associationCheck (catalogue.drop 0) (block00 ++ block01 ++ block02 ++ block03 ++ block04 ++ block05 ++ block06 ++ block07 ++ block08 ++ block09 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ []) = true
  apply associationSuffix 0 12 block00Passed
  apply associationSuffix 12 12 block01Passed
  apply associationSuffix 24 12 block02Passed
  apply associationSuffix 36 12 block03Passed
  apply associationSuffix 48 12 block04Passed
  apply associationSuffix 60 12 block05Passed
  apply associationSuffix 72 12 block06Passed
  apply associationSuffix 84 12 block07Passed
  apply associationSuffix 96 12 block08Passed
  apply associationSuffix 108 12 block09Passed
  apply associationSuffix 120 12 block10Passed
  apply associationSuffix 132 12 block11Passed
  apply associationSuffix 144 12 block12Passed
  apply associationSuffix 156 12 block13Passed
  apply associationSuffix 168 12 block14Passed
  apply associationSuffix 180 12 block15Passed
  apply associationSuffix 192 12 block16Passed
  apply associationSuffix 204 12 block17Passed
  apply associationSuffix 216 12 block18Passed
  apply associationSuffix 228 12 block19Passed
  apply associationSuffix 240 12 block20Passed
  apply associationSuffix 252 12 block21Passed
  apply associationSuffix 264 12 block22Passed
  apply associationSuffix 276 12 block23Passed
  apply associationSuffix 288 12 block24Passed
  apply associationSuffix 300 12 block25Passed
  apply associationSuffix 312 12 block26Passed
  apply associationSuffix 324 12 block27Passed
  apply associationSuffix 336 12 block28Passed
  apply associationSuffix 348 12 block29Passed
  apply associationSuffix 360 12 block30Passed
  apply associationSuffix 372 2 block31Passed
  decide +kernel

theorem expensiveExact (r : ChiReadoutUpper.Row) (listed : r ∈ catalogue)
    (expensive : dimension r < r.gates.length) : IsLeast (costs r) r.gates.length :=
  exactExpensive reductions checkedAssociation r listed expensive

#print axioms expensiveExact
end ChiAllResults
