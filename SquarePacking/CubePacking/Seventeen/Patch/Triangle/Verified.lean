module

public import SquarePacking.CubePacking.Seventeen.Patch.Triangle.Test

/-! # A kernel-checked cover for the patch triangle

Regenerate with verification/seventeen_triangle.py.
-/

public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Triangle

set_option maxRecDepth 10000

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box0 : Covered ⟨⟨0, 32768⟩, ⟨-65536, -32768⟩, ⟨-65536, 0⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyz-xy-zxy-z-daxyhdadzxyz-xy-z-daz-xyedadxyzxydda--adxyzxyzxy\
      -hahzh-ch-c".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box1 : Covered ⟨⟨0, 16384⟩, ⟨-32768, -16384⟩, ⟨-65536, -32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyzxyz-dz-ddxyd-azxyzxybbbdzxyefb-d-d-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box2 : Covered ⟨⟨0, 16384⟩, ⟨-16384, 0⟩, ⟨-65536, -32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyzxyzxyzbbzb-b-zxyzb-zxybbb-b-d-zxyzxyzxyfzb-b-zxyzb-zxybbb-\
      b-d-zxyzxyzxyddb-zxydzd-b-d-zxyzxyzd-zd-c-zxyzh-ha-c-c-c-c-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box3 : Covered ⟨⟨16384, 32768⟩, ⟨-32768, 0⟩, ⟨-65536, -32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "d".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box4 : Covered ⟨⟨0, 32768⟩, ⟨-32768, 0⟩, ⟨-32768, 0⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box5 : Covered ⟨⟨32768, 65536⟩, ⟨-65536, 0⟩, ⟨-65536, 0⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yzaazaxaj".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box6 : Covered ⟨⟨0, 32768⟩, ⟨-65536, -32768⟩, ⟨0, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zaa".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box7 : Covered ⟨⟨0, 32768⟩, ⟨-32768, 0⟩, ⟨0, 32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box8 : Covered ⟨⟨0, 16384⟩, ⟨-32768, -16384⟩, ⟨32768, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "j".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box9 : Covered ⟨⟨0, 16384⟩, ⟨-16384, 0⟩, ⟨32768, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box10 : Covered ⟨⟨0, 8192⟩, ⟨-16384, -8192⟩, ⟨49152, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "g".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box11 : Covered ⟨⟨0, 8192⟩, ⟨-8192, 0⟩, ⟨49152, 57344⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box12 : Covered ⟨⟨0, 4096⟩, ⟨-8192, -4096⟩, ⟨57344, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "a".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box13 : Covered ⟨⟨0, 4096⟩, ⟨-4096, 0⟩, ⟨57344, 61440⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box14 : Covered ⟨⟨0, 2048⟩, ⟨-4096, -2048⟩, ⟨61440, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "a".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box15 : Covered ⟨⟨0, 2048⟩, ⟨-2048, 0⟩, ⟨61440, 63488⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box16 : Covered ⟨⟨0, 1024⟩, ⟨-2048, 0⟩, ⟨63488, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yaz-xyaz-xcyaz-jyaz-xyaz-xajyaz-xyaz-xajyaz-xjyaz-b".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box17 : Covered ⟨⟨1024, 2048⟩, ⟨-2048, 0⟩, ⟨63488, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yaz-xyaz-xyaz-xyaz-xyaz-bybz-bybz-xybz-bybz-byjz-xybz-xybz-byb\
      z-bybz-xybz-bybz-byjz-xyz-bz-xybz-xybz-bbybz-xbbyz-bz-xybz-xbb\
      ybz-xbb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box18 : Covered ⟨⟨2048, 4096⟩, ⟨-4096, -2048⟩, ⟨61440, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "j".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box19 : Covered ⟨⟨2048, 4096⟩, ⟨-2048, 0⟩, ⟨61440, 63488⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box20 : Covered ⟨⟨2048, 3072⟩, ⟨-2048, 0⟩, ⟨63488, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-jz-xyz-bz-xyz-bz-xybz-xbbybz-xbbyz-bz-xybz-xbbybz-xbbyz-bz-\
      xyz-bz-xybz-xbbybz-xbbyz-bz-xybz-xbbybz-xbb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box21 : Covered ⟨⟨3072, 4096⟩, ⟨-2048, 0⟩, ⟨63488, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xaaz-xyz-bz-xyz-bz-xybz-xbbybz-xbbyz-bz-xybz-xbbybz-byz-bz-\
      xyz-bz-xybz-bybz-byz-bz-xybz-bybzbb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box22 : Covered ⟨⟨4096, 8192⟩, ⟨-8192, -4096⟩, ⟨57344, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "j".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box23 : Covered ⟨⟨4096, 8192⟩, ⟨-4096, 0⟩, ⟨57344, 61440⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box24 : Covered ⟨⟨4096, 6144⟩, ⟨-4096, -2048⟩, ⟨61440, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-j".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box25 : Covered ⟨⟨4096, 6144⟩, ⟨-2048, 0⟩, ⟨61440, 63488⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box26 : Covered ⟨⟨4096, 5120⟩, ⟨-2048, 0⟩, ⟨63488, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-bz-xyz-bz-xyz-bz-xybzb-ybzb-yz-bz-xybzb-ybzb-yz-bz-xyz-bz-x\
      ybzb-ybzb-yz-bz-xybzb-ybzb-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box27 : Covered ⟨⟨5120, 6144⟩, ⟨-2048, 0⟩, ⟨63488, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-bz-xyz-bz-xybz-xybzb-ybzb-ybz-xybzb-ybzb-yz-bz-xybzx-bxybzb\
      -bybzxbb-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box28 : Covered ⟨⟨6144, 8192⟩, ⟨-4096, 0⟩, ⟨61440, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-bz-xyz-bz-xyz-bz-xybzxbb-ybzxbb-yz-bz-xybzxbb-ybzxbb-yz-bz-\
      xyz-bz-xybzxbb-ybzb-yzbbzx-ybz-bxybzb-ybzb-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box29 : Covered ⟨⟨8192, 16384⟩, ⟨-16384, -8192⟩, ⟨49152, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "j".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box30 : Covered ⟨⟨8192, 16384⟩, ⟨-8192, 0⟩, ⟨49152, 57344⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box31 : Covered ⟨⟨8192, 12288⟩, ⟨-8192, -4096⟩, ⟨57344, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-b".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box32 : Covered ⟨⟨8192, 12288⟩, ⟨-4096, 0⟩, ⟨57344, 61440⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box33 : Covered ⟨⟨8192, 10240⟩, ⟨-4096, 0⟩, ⟨61440, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-bz-xyz-bz-xyzb-zxybz-bybz-b-ybzxybz-bybz-b-yz-bz-xybzxybz-b\
      ybz-b-ybzxybz-bb-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box34 : Covered ⟨⟨10240, 12288⟩, ⟨-4096, 0⟩, ⟨61440, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-bz-xyz-bz-xybzxbb-ybzxbb-yzbbzxybz-x-bybz-bxybzxbb--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box35 : Covered ⟨⟨12288, 16384⟩, ⟨-8192, 0⟩, ⟨57344, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-bz-xyz-bz-xyzb-zxybz-bybz-b-ybzxybz-bybzbb-yzbbzx-ybz-x-bxy\
      bzxybzb-ybzb--ybzxybzb-b-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box36 : Covered ⟨⟨16384, 32768⟩, ⟨-32768, -16384⟩, ⟨32768, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zaa".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box37 : Covered ⟨⟨16384, 32768⟩, ⟨-16384, 0⟩, ⟨32768, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box38 : Covered ⟨⟨16384, 24576⟩, ⟨-16384, 0⟩, ⟨49152, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-az-xyz-bz-xyzb-zxybz-xbbybz-xbb-ybzxybz-bybzbb-yzabzxyz-b-y\
      z-bz-xybz-bybz-bxybzxybzb-ybzb--ybzxybzb---".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box39 : Covered ⟨⟨24576, 32768⟩, ⟨-16384, 0⟩, ⟨49152, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yzaazx-yaz-x-yfz-xybz-x-ybz-bybz-xybz-bybzbbxyza-zxyz-bz-xybzb\
      bybzb-ybzxyb-ybz-bxybzb-ybzb--yza-zxybzxybz-bybzxbbb-ybzxybzxb\
      b----".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box40 : Covered ⟨⟨32768, 65536⟩, ⟨-65536, -32768⟩, ⟨0, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zaa".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box41 : Covered ⟨⟨32768, 49152⟩, ⟨-32768, 0⟩, ⟨0, 32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yj-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box42 : Covered ⟨⟨49152, 65536⟩, ⟨-32768, -16384⟩, ⟨0, 32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zaa".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box43 : Covered ⟨⟨49152, 57344⟩, ⟨-16384, 0⟩, ⟨0, 16384⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box44 : Covered ⟨⟨57344, 65536⟩, ⟨-16384, -8192⟩, ⟨0, 16384⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zaa".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box45 : Covered ⟨⟨57344, 65536⟩, ⟨-8192, 0⟩, ⟨0, 8192⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "x-yzaazx-yazjx-yazaax-yzaazx-yazgx-cx-yczx-yazacxcyczcc".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box46 : Covered ⟨⟨57344, 65536⟩, ⟨-8192, 0⟩, ⟨8192, 16384⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "x-yzaczx-yzaczx-yczxyczcc-xyczcc-xycz-x-yczccyzcczxyczcc-xyczc\
      --xycz-x-ycz-x-hyzcczxyczx-yczccxycz-cyczcc-xyczxyczcc-xyczcc-\
      -".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box47 : Covered ⟨⟨49152, 57344⟩, ⟨-16384, 0⟩, ⟨16384, 32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-az-x-ycz-x-ycz-x-yczcc".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box48 : Covered ⟨⟨57344, 65536⟩, ⟨-16384, -8192⟩, ⟨16384, 32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zaa".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box49 : Covered ⟨⟨57344, 65536⟩, ⟨-8192, 0⟩, ⟨16384, 24576⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xyz-az-x-ycz-x-yczx-hxchyzcczxyzcczx-yczx-yczccxhyczccxycz-x-h\
      yczxh-xyczc---xyzcczxyczxchxh--xyczxh----".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box50 : Covered ⟨⟨57344, 65536⟩, ⟨-8192, 0⟩, ⟨24576, 32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xyzcczxycz-x-ycz-hyczxyczhhyczxh--xyczhxh--xyczxycz-cyczhhxycz\
      h----".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box51 : Covered ⟨⟨32768, 49152⟩, ⟨-32768, -16384⟩, ⟨32768, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zaa".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box52 : Covered ⟨⟨32768, 40960⟩, ⟨-16384, 0⟩, ⟨32768, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "ya-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box53 : Covered ⟨⟨40960, 49152⟩, ⟨-16384, -8192⟩, ⟨32768, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "a".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box54 : Covered ⟨⟨40960, 49152⟩, ⟨-8192, 0⟩, ⟨32768, 40960⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box55 : Covered ⟨⟨40960, 45056⟩, ⟨-8192, 0⟩, ⟨40960, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yaz-x-yaz-xyaz-xyaz-x-eyazexeeyazxyaz-eyazx-exeexyezxee--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box56 : Covered ⟨⟨45056, 49152⟩, ⟨-8192, -4096⟩, ⟨40960, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "e".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box57 : Covered ⟨⟨45056, 49152⟩, ⟨-4096, 0⟩, ⟨40960, 45056⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "x-ydz-xydz-xydz-x-ydz-gydzx-ixydzgiydzi-ydzxydz-iydzixiydzd-xy\
      dzxii--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box58 : Covered ⟨⟨45056, 47104⟩, ⟨-4096, 0⟩, ⟨45056, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yezxyaz-xyaz-x-eyez-xyez-eyezeeyezxya-yezx-yez-gxyez-xegyezxgg\
      xg-xyezxyez-eyezxeexe-xyezxe---yezxyezxyeze-----xyezxyezxeyeze\
      -----".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box59 : Covered ⟨⟨47104, 49152⟩, ⟨-4096, 0⟩, ⟨45056, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yza-zxyza-zxyezxyezgxggyezxgg------".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box60 : Covered ⟨⟨32768, 40960⟩, ⟨-16384, -8192⟩, ⟨49152, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "za-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box61 : Covered ⟨⟨32768, 36864⟩, ⟨-8192, 0⟩, ⟨49152, 57344⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yaz-xyfz-xybzx-ybz-bxybzb-ybzb-ybzxybz-bybzxbbb-yfzxyfz-xyfz-x\
      -ybz-byfz-xybzfbybzf-yfzx-yfz-fxyfzxffxybzf--yfzxff-xybzxybzxb\
      b----".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box62 : Covered ⟨⟨36864, 40960⟩, ⟨-8192, 0⟩, ⟨49152, 57344⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yazxyaz-x-yaz-xfyazffyazx-yaz-x-yaz-x-fxyazx-yaz-fxyazf-yfzf-y\
      azxyazfxffyazxff--xyfzxyfzxyfz-fyfzff-yfzxyfzf-----".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box63 : Covered ⟨⟨32768, 40960⟩, ⟨-8192, 0⟩, ⟨57344, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box64 : Covered ⟨⟨40960, 49152⟩, ⟨-16384, -8192⟩, ⟨49152, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "za-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box65 : Covered ⟨⟨40960, 45056⟩, ⟨-8192, -4096⟩, ⟨49152, 57344⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "za-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box66 : Covered ⟨⟨40960, 45056⟩, ⟨-4096, 0⟩, ⟨49152, 53248⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xyazxyaz-xyaz-xfyazffyazxyaz-fyazffxyazf--yazxyaz-xyaz-fyazexe\
      fyazx-yaz-exyazxee-yazxe--xyazxyazf-----yza-zxyezxyezxyazeeyaz\
      e------".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box67 : Covered ⟨⟨40960, 45056⟩, ⟨-4096, 0⟩, ⟨53248, 57344⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box68 : Covered ⟨⟨45056, 49152⟩, ⟨-8192, 0⟩, ⟨49152, 57344⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box69 : Covered ⟨⟨40960, 49152⟩, ⟨-8192, 0⟩, ⟨57344, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box70 : Covered ⟨⟨49152, 65536⟩, ⟨-32768, -16384⟩, ⟨32768, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "za-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box71 : Covered ⟨⟨49152, 57344⟩, ⟨-16384, -8192⟩, ⟨32768, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zaa".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box72 : Covered ⟨⟨49152, 53248⟩, ⟨-8192, 0⟩, ⟨32768, 40960⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "ydz-xydz-x-ydz-x-ydz-dydzx-ycz-xycz-dyczx-cxddxydzx-ycz-dxydzd\
      dydzxd--ydzxyczxddxd---".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box73 : Covered ⟨⟨53248, 57344⟩, ⟨-8192, 0⟩, ⟨32768, 40960⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yzaazxycz-xycz-x-cyczx-cxcyczc-yczxyczccyczh-xyczxc---xyzc-zxy\
      czxycz-cyczcxc-xyczxc------".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box74 : Covered ⟨⟨49152, 57344⟩, ⟨-8192, 0⟩, ⟨40960, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xyza-zxydzxydz-xydz-x-dydzdxd-ydzxydz-dydzddxydzd--xydzxydzxdd\
      -------".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box75 : Covered ⟨⟨57344, 65536⟩, ⟨-16384, 0⟩, ⟨32768, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box76 : Covered ⟨⟨49152, 65536⟩, ⟨-16384, 0⟩, ⟨49152, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box77 : Covered ⟨⟨0, 32768⟩, ⟨0, 32768⟩, ⟨-65536, 0⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyzxyzxyzc-aa-aa-aa-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box78 : Covered ⟨⟨0, 32768⟩, ⟨32768, 65536⟩, ⟨-65536, 0⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zaxy-zaxdy-zaxcy-zaxccyza-zaxy-zaxy-zaxyc-yc-yzaxcy-czaxyzaxcc\
      -yzcxyc---yzax-y-zax-y-czaxyzaxy-zaxccyczaxyc-yc--yzaxyzaxcc-y\
      zaxc---".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box79 : Covered ⟨⟨32768, 65536⟩, ⟨0, 32768⟩, ⟨-65536, -32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "a".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box80 : Covered ⟨⟨32768, 49152⟩, ⟨0, 32768⟩, ⟨-32768, 0⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "y-za-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box81 : Covered ⟨⟨49152, 65536⟩, ⟨0, 32768⟩, ⟨-32768, 0⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yzax-yzax-yzax-yggzax-ygjzax-yzax-yzax-czaxcczaxy-cyzaxc-zaxc-\
      zaxy-zax-y-zax-cyzaxy-zax-yccyzaxycc-zaxyczac-zaxyzaxy-cycczax\
      ycc--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box82 : Covered ⟨⟨32768, 65536⟩, ⟨32768, 65536⟩, ⟨-65536, -32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "a".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box83 : Covered ⟨⟨32768, 49152⟩, ⟨32768, 65536⟩, ⟨-32768, 0⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yzaxy-za-yza-zaxy-zax-cyzax-czaxyccyc-zaxyzaxy-zaxy-zaxccyczax\
      c-yzaxcycczaxyzaxcc---yzaxyzaxyc-yc----".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box84 : Covered ⟨⟨49152, 65536⟩, ⟨32768, 65536⟩, ⟨-32768, 0⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yzaxyzaxy-zaxccyzaxcycczaxyc--zaxyzaxycc-----".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box85 : Covered ⟨⟨0, 32768⟩, ⟨0, 32768⟩, ⟨0, 32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box86 : Covered ⟨⟨0, 16384⟩, ⟨0, 16384⟩, ⟨32768, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box87 : Covered ⟨⟨0, 8192⟩, ⟨0, 8192⟩, ⟨49152, 57344⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box88 : Covered ⟨⟨0, 4096⟩, ⟨0, 4096⟩, ⟨57344, 61440⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box89 : Covered ⟨⟨0, 2048⟩, ⟨0, 2048⟩, ⟨61440, 63488⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box90 : Covered ⟨⟨0, 1024⟩, ⟨0, 1024⟩, ⟨63488, 64512⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box91 : Covered ⟨⟨0, 512⟩, ⟨0, 1024⟩, ⟨64512, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyz-xccz-xcyccyz-xycz-jyz-jz-xajz-xyz-xaaz-xabyz-xyaayaaz-x\
      bbz-xyz-xdyddz-xdyddyz-xyz-bz-byz-bz-bz-xyfeyz-bb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box92 : Covered ⟨⟨512, 1024⟩, ⟨0, 512⟩, ⟨64512, 65024⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box93 : Covered ⟨⟨512, 768⟩, ⟨0, 512⟩, ⟨65024, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyz-xjyaaz-xyaayjbyz-xyjjyjz-bz-xyz-bbyz-bbz-xyz-xybbybbz-x\
      bbyz-xybbybbz-xbb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box94 : Covered ⟨⟨768, 1024⟩, ⟨0, 512⟩, ⟨65024, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyz-xyz-bz-byz-bz-bz-xyz-bbyz-bbyz-xyz-bz-byz-bz-bz-xyz-bby\
      z-bbz-xyz-xybbybbz-xbbyz-xybbybbz-xbb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box95 : Covered ⟨⟨512, 1024⟩, ⟨512, 1024⟩, ⟨64512, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyz-bz-byz-bz-bz-xyz-bbyz-bbyz-xyz-bz-byz-bz-bz-xyz-bbyz\
      -bb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box96 : Covered ⟨⟨0, 1024⟩, ⟨1024, 2048⟩, ⟨63488, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyz-xdez-xbbyz-xybbybbz-xbbz-xyz-fz-byz-bz-byz-xyz-xybby\
      bbz-xbbyz-xybbybbz-xbbz-xyz-bz-byz-bz-b".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box97 : Covered ⟨⟨1024, 2048⟩, ⟨0, 1024⟩, ⟨63488, 64512⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box98 : Covered ⟨⟨1024, 1536⟩, ⟨0, 512⟩, ⟨64512, 65024⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box99 : Covered ⟨⟨1024, 1280⟩, ⟨0, 512⟩, ⟨65024, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyz-xyz-bz-byz-bz-bz-xyz-bbyz-bbyz-xyz-bz-byz-bz-bz-xyz-bby\
      z-bbz-xyz-xybbybbz-xbbyz-xybbybbz-xbb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box100 : Covered ⟨⟨1280, 1536⟩, ⟨0, 512⟩, ⟨65024, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyz-xyz-bz-byz-bz-bz-xyz-bbyz-bbyz-xyz-bz-byz-bz-bz-xybbybb\
      z-xyz-xbbz-xbbyz-xbbz-xbb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box101 : Covered ⟨⟨1024, 1536⟩, ⟨512, 1024⟩, ⟨64512, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyz-bz-byz-bz-bz-xyz-bbyz-bbyz-xyz-bz-byz-bz-bz-xyz-bbyz\
      -bb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box102 : Covered ⟨⟨1536, 2048⟩, ⟨0, 512⟩, ⟨64512, 65024⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box103 : Covered ⟨⟨1536, 1792⟩, ⟨0, 512⟩, ⟨65024, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyz-xyz-bz-byz-bz-bz-xybbybbyz-xyz-bz-byz-bz-bz-xybbybbz-xy\
      z-xbbz-xbbyz-xbbz-xbb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box104 : Covered ⟨⟨1792, 2048⟩, ⟨0, 512⟩, ⟨65024, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyz-xyz-bz-byz-bz-bz-xybbybbyz-xyz-bz-byz-bz-bz-xybbybbz-xy\
      z-xbbz-byz-xbbz-b".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box105 : Covered ⟨⟨1536, 2048⟩, ⟨512, 1024⟩, ⟨64512, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyz-bz-byz-bz-bz-xyz-bbybbyz-xyz-bz-byz-bz-bz-xybbybb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box106 : Covered ⟨⟨1024, 2048⟩, ⟨1024, 2048⟩, ⟨63488, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyz-xybbybbz-xbbyz-xybbbz-xbbz-xyz-bz-byz-bz-byz-xyz-xbb\
      z-xbbyz-xbbz-xbbz-xyz-bz-byz-bz-b".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box107 : Covered ⟨⟨0, 2048⟩, ⟨2048, 4096⟩, ⟨61440, 63488⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box108 : Covered ⟨⟨0, 1024⟩, ⟨2048, 4096⟩, ⟨63488, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyz-xyz-beyz-bbz-xybbybbyz-xyz-bbyz-bbz-xybbybbz-xyz-xbbz-b\
      yz-xbbz-b".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box109 : Covered ⟨⟨1024, 2048⟩, ⟨2048, 4096⟩, ⟨63488, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyz-xyz-bbyz-bbz-xybbbyz-xyz-bbybbz-xbbz-xyz-xbbz-byz-xbbz-\
      b".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box110 : Covered ⟨⟨2048, 4096⟩, ⟨0, 2048⟩, ⟨61440, 63488⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box111 : Covered ⟨⟨2048, 3072⟩, ⟨0, 1024⟩, ⟨63488, 64512⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box112 : Covered ⟨⟨2048, 2560⟩, ⟨0, 512⟩, ⟨64512, 65024⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box113 : Covered ⟨⟨2048, 2304⟩, ⟨0, 512⟩, ⟨65024, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyz-xyz-bz-byz-bz-bz-xybbybbyz-xyz-bz-byz-bbz-xybbybbz-xyz-\
      xbbz-byz-xbbz-b".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box114 : Covered ⟨⟨2304, 2560⟩, ⟨0, 512⟩, ⟨65024, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyz-xyz-bbyz-bbz-xybbybbyz-xyz-bbyz-bbz-xybbybbz-xyz-xbbz-b\
      yz-xbbz-b".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box115 : Covered ⟨⟨2048, 2560⟩, ⟨512, 1024⟩, ⟨64512, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyz-bz-byz-bz-bz-xybbybbyz-xyz-bz-byz-bz-bz-xybbybb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box116 : Covered ⟨⟨2560, 3072⟩, ⟨0, 512⟩, ⟨64512, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyz-xyz-bbyz-bbz-xybbybbyz-xyz-bbyz-bbz-xbbz-xyz-xbbz-by\
      z-xbbz-byz-xyz-xyz-bbyzbbbz-xbbyz-xybbybbz-xbbz-xyz-xbbz-byz-b\
      z-b".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box117 : Covered ⟨⟨2560, 3072⟩, ⟨512, 1024⟩, ⟨64512, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyz-bz-byz-bbz-xybbybbyz-xyz-bbyz-bbz-xybbybb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box118 : Covered ⟨⟨2048, 3072⟩, ⟨1024, 2048⟩, ⟨63488, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyz-xbbz-byz-xbbz-bz-xyz-bz-byz-bz-byz-xyz-xbbz-byz-xbbz\
      -bz-xyz-bz-byz-bz-b".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box119 : Covered ⟨⟨3072, 4096⟩, ⟨0, 1024⟩, ⟨63488, 64512⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box120 : Covered ⟨⟨3072, 3584⟩, ⟨0, 512⟩, ⟨64512, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyz-xybbybbz-xbbyz-xybbybbz-xbbz-xyz-bz-byz-bz-byz-xyz-x\
      ybbybbz-xbbyz-xybbybbz-xbbz-xyz-bz-byz-bz-b".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box121 : Covered ⟨⟨3072, 3584⟩, ⟨512, 1024⟩, ⟨64512, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyz-bbyz-bbz-xybbybbyz-xyz-bbyz-bbz-xbb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box122 : Covered ⟨⟨3584, 4096⟩, ⟨0, 512⟩, ⟨64512, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyz-xybbybbz-xbbyz-xybbybbz-xbbz-xyz-bz-byz-bz-byz-xyz-x\
      bbz-xbbyzx-bxbbzx-bxbbz-xyz-bz-byzbbzbb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box123 : Covered ⟨⟨3584, 4096⟩, ⟨512, 1024⟩, ⟨64512, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xybbybbz-xbbyz-xybbybbz-xbb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box124 : Covered ⟨⟨3072, 4096⟩, ⟨1024, 2048⟩, ⟨63488, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyz-xbbz-byz-xbbz-bz-xyz-bbyz-bbyz-xyz-bz-byz-bz-bz-xyz-\
      bbyz-bb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box125 : Covered ⟨⟨2048, 4096⟩, ⟨2048, 4096⟩, ⟨61440, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyz-xybbybbz-xbbyz-xybbybbz-xbbz-xyz-bz-byz-bz-byz-xyz-x\
      ybbybbz-xbbyz-xbbz-xbbz-xyz-bz-byz-bz-b".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box126 : Covered ⟨⟨0, 4096⟩, ⟨4096, 8192⟩, ⟨57344, 61440⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box127 : Covered ⟨⟨0, 2048⟩, ⟨4096, 8192⟩, ⟨61440, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyz-xyz-bz-byz-bz-bz-xybbybbyz-xyz-bz-byz-bbz-xybbybbz-xyz-\
      xbbz-xbbyz-xbbz-b".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box128 : Covered ⟨⟨2048, 4096⟩, ⟨4096, 8192⟩, ⟨61440, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyz-xyz-bbyz-bbz-xybbbyz-xybbybbz-xbbz-xyz-xbbz-byz-bz-b".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box129 : Covered ⟨⟨4096, 8192⟩, ⟨0, 4096⟩, ⟨57344, 61440⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box130 : Covered ⟨⟨4096, 6144⟩, ⟨0, 2048⟩, ⟨61440, 63488⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box131 : Covered ⟨⟨4096, 5120⟩, ⟨0, 1024⟩, ⟨63488, 64512⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box132 : Covered ⟨⟨4096, 4608⟩, ⟨0, 1024⟩, ⟨64512, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyz-xyzxbb-zb-yzxbb-zb-z-xyzb-zb-yzb-zb-yz-xyzxbb-zb-yzxbb-\
      zb-z-xyzb-zb-yzb-bz-xyz-xybbybbz-xbbyz-xybbybbz-xbb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box133 : Covered ⟨⟨4608, 5120⟩, ⟨0, 1024⟩, ⟨64512, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyz-xyzxbb-zb-yzxbb-zb-z-xyzb-byzb-byz-xyzxbb-zb-yzb-zb-z-x\
      yzb-byzb-bz-xyz-xybbybbz-xbbyz-xbbz-xbb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box134 : Covered ⟨⟨4096, 5120⟩, ⟨1024, 2048⟩, ⟨63488, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyz-bz-byz-bz-bz-xyz-bbybbyz-xyz-bz-byz-bz-bz-xybbybb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box135 : Covered ⟨⟨5120, 6144⟩, ⟨0, 1024⟩, ⟨63488, 64512⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box136 : Covered ⟨⟨5120, 5632⟩, ⟨0, 1024⟩, ⟨64512, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyz-xyzb-zb-yzb-zb-z-xyzb-byzb-byz-xyzb-zb-yzb-zb-z-xybbybb\
      z-xyz-xbbz-byz-xbbz-b".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box137 : Covered ⟨⟨5632, 6144⟩, ⟨0, 1024⟩, ⟨64512, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyzx-yz-bz-bxyzb-zb-yzb-zb-zx-ybbxybbybbyzxyz-bz-byz-bz-b-z\
      xybbybb-z-xyzxbbxbbzbbyzxbb-zb-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box138 : Covered ⟨⟨5120, 6144⟩, ⟨1024, 2048⟩, ⟨63488, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyz-bz-byz-bzbbz-xybbybbyz-xyzbbbyzb-bz-xybbb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box139 : Covered ⟨⟨4096, 6144⟩, ⟨2048, 4096⟩, ⟨61440, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyz-xbbz-byz-xbbz-bz-xyz-bz-byz-bbyz-xyz-xbbz-byz-xbbz-b\
      z-xyz-bbyz-bb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box140 : Covered ⟨⟨6144, 8192⟩, ⟨0, 2048⟩, ⟨61440, 63488⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box141 : Covered ⟨⟨6144, 7168⟩, ⟨0, 1024⟩, ⟨63488, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyzxyz-bbyz-bb-zxybbybb-yzxyz-bbyz-bb-zxbb-z-xyzxbb-zb-y\
      zb-zb-yz-xyzxyz-bbyz-bb-zxbb-yzxybbybb-zxbb-z-xyzb-zb-yzb-zb-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box142 : Covered ⟨⟨6144, 7168⟩, ⟨1024, 2048⟩, ⟨63488, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyzb-byzb-bz-xbbyz-xybbybbz-xbb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box143 : Covered ⟨⟨7168, 8192⟩, ⟨0, 1024⟩, ⟨63488, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyzxybbybb-zxbb-yzxybbybb-zxbb-z-xyzb-zb-yzb-zb-yzx-yz-x\
      -bz-bxyzxybbb-zxbb-yzxbb-zb-zx-yz-bbxyzb-zb-yzb-b".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box144 : Covered ⟨⟨7168, 8192⟩, ⟨1024, 2048⟩, ⟨63488, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xybbybbz-xbbyzx-ybbxybbybbzxbbxbb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box145 : Covered ⟨⟨6144, 8192⟩, ⟨2048, 4096⟩, ⟨61440, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyz-bz-byz-bz-bz-xybbybbyz-xyz-bzbbyzbbzbbz-xybbybb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box146 : Covered ⟨⟨4096, 8192⟩, ⟨4096, 8192⟩, ⟨57344, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyz-xybbybbz-xbbyz-xbbz-bz-xyz-bz-byz-bz-byz-xyz-xbbz-by\
      z-xbbz-bz-xyz-bbyz-bb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box147 : Covered ⟨⟨0, 8192⟩, ⟨8192, 16384⟩, ⟨49152, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyz-xyz-bz-byz-bz-bz-xybbybbyz-xyz-bbyz-bbz-xybbbz-xyz-x\
      bbzxbbxbbyz-xbbzbbyz-xyz-xybbybbz-xbbyz-xbbz-bz-xyz-bzbbyzbbb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box148 : Covered ⟨⟨8192, 16384⟩, ⟨0, 8192⟩, ⟨49152, 57344⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box149 : Covered ⟨⟨8192, 12288⟩, ⟨0, 4096⟩, ⟨57344, 61440⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box150 : Covered ⟨⟨8192, 10240⟩, ⟨0, 2048⟩, ⟨61440, 63488⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box151 : Covered ⟨⟨8192, 9216⟩, ⟨0, 2048⟩, ⟨63488, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyzxyz-xbbz-byz-xbbz-b-zxyz-bbyz-bb-yzxyz-xbbz-byz-xbbz-b-z\
      xyz-bbybb-z-xyzxbb-zb-yzxbb-zb-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box152 : Covered ⟨⟨9216, 10240⟩, ⟨0, 2048⟩, ⟨63488, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyzxyz-bz-byz-bz-b-zxybbybb-yzxyz-bz-byzbbzbb-zxybbybb-z-xy\
      zxbb-zb-yzxbb-zb-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box153 : Covered ⟨⟨8192, 10240⟩, ⟨2048, 4096⟩, ⟨61440, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyzb-byzb-bz-xbbyz-xyzb-bybbz-xbb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box154 : Covered ⟨⟨10240, 12288⟩, ⟨0, 2048⟩, ⟨61440, 63488⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box155 : Covered ⟨⟨10240, 11264⟩, ⟨0, 2048⟩, ⟨63488, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyzxyzb-byzb-b-zxybbb-yzxyzb-byzb-b-zxbb-z-xyzb-zb-yzb-zb-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box156 : Covered ⟨⟨11264, 12288⟩, ⟨0, 2048⟩, ⟨63488, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yzxyz-x-ybbz-xbbyz-xybbybbz-xbbxyzxyzb-bybb-zxbb--zxyz-bbyz-bb\
      xyzb-zb--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box157 : Covered ⟨⟨10240, 12288⟩, ⟨2048, 4096⟩, ⟨61440, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyzx-ybbxybbybbzx-bxbbyzxybbbxyb--zb-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box158 : Covered ⟨⟨8192, 12288⟩, ⟨4096, 8192⟩, ⟨57344, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyz-bz-byz-bzbbz-xybbybbyz-xyzbbbyzb-bz-xbb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box159 : Covered ⟨⟨12288, 16384⟩, ⟨0, 4096⟩, ⟨57344, 61440⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box160 : Covered ⟨⟨12288, 14336⟩, ⟨0, 4096⟩, ⟨61440, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyzxyz-xybbbz-byz-xbbz-b-zxyz-bbyz-bb-yzxyz-xbbz-byzx-bxbbz\
      bb-zxybbybb-z-xyzxbb-zb-yzxbb-zb-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box161 : Covered ⟨⟨14336, 16384⟩, ⟨0, 4096⟩, ⟨61440, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yzx-yz-x-yz-bbz-x-bxyzxyzb-zb-yzb-zb--zxybbybb-yzxyzb-byzb-b-z\
      xbb-zx-yz-bbxyzb-zb-yzb-zb-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box162 : Covered ⟨⟨12288, 16384⟩, ⟨4096, 8192⟩, ⟨57344, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyzb-bybbzx-bxbbyzxy-bbxybbbzbb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box163 : Covered ⟨⟨8192, 16384⟩, ⟨8192, 16384⟩, ⟨49152, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-xyz-xbbz-byz-bzbbz-xyzbbbybbyz-xyzbbbyzb-bzx-y-fxbb".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box164 : Covered ⟨⟨0, 16384⟩, ⟨16384, 32768⟩, ⟨32768, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box165 : Covered ⟨⟨0, 8192⟩, ⟨16384, 32768⟩, ⟨49152, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyz-xyzxbb-zb-yzb-zb-zxy-fyffxyzb-zb-yzb-byz-xyzb-bybbzxyff\
      yfexyb-bzxy-z-xeey-z-xeexyzxyeeyee-zxyeef-yzxff-zxff-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box166 : Covered ⟨⟨8192, 16384⟩, ⟨16384, 32768⟩, ⟨49152, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyzxy-fy-fxbbzxffxb-yzxyfbybbbzxfb-zxy-z-fyz-fz-exyzxff-zf-\
      yzf-zb-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box167 : Covered ⟨⟨16384, 32768⟩, ⟨0, 16384⟩, ⟨32768, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box168 : Covered ⟨⟨16384, 24576⟩, ⟨0, 8192⟩, ⟨49152, 57344⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box169 : Covered ⟨⟨16384, 20480⟩, ⟨0, 8192⟩, ⟨57344, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyzxyz-xyz-bbyz-bbz-xbbyz-xybbybbz-b-zxyz-bbyz-bb-yzxyz-xyb\
      bybbz-byzxbbxb-zbb-zxyz-bbybb-z-xyzxbb-zb-yzb-zb-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box170 : Covered ⟨⟨20480, 24576⟩, ⟨0, 8192⟩, ⟨57344, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yzxy-z-x-byz-xyz-bz-byz-bbz-xbbxyzxyzxbb-zb-yzxbb-zb--zxybbybb\
      -yzxyzb-zb---zxb--zxyz-bz-byz-bz-bxyzb-b-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box171 : Covered ⟨⟨16384, 24576⟩, ⟨8192, 16384⟩, ⟨49152, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyzx-yz-bz-bxybbybbzxyz-bbybbbyzxyz-bz-byz-bbxb-zxybbb-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box172 : Covered ⟨⟨24576, 32768⟩, ⟨0, 8192⟩, ⟨49152, 57344⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "x-yz-x-yz-xyz-x-yz-bbz-x-byz-xyz-bbyzbbbz-xbbz-xyz-bz-byz-bz-b\
      z-xy-z-fyz-xybbybbz-b".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box173 : Covered ⟨⟨24576, 28672⟩, ⟨0, 8192⟩, ⟨57344, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yzxyz-xyzbbbyzb-bz-xbbyzxy-z-byz-xbbz-bxyzb-byzb-bzxyz-bbybbxb\
      --zxyz-bzbbyzxbbbzbb-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box174 : Covered ⟨⟨28672, 32768⟩, ⟨0, 8192⟩, ⟨57344, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yzxyzxyz-xbbz-byzxybbybbxb-zbb-zxybbybb-yzxyzxybbybb-zb---zxyb\
      b---zxyzb-zb-yzb-b-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box175 : Covered ⟨⟨24576, 32768⟩, ⟨8192, 16384⟩, ⟨49152, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxy-z-x-fyz-xyfeyfez-fxyzxybbybb-zxbb-yzxybb--zb-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box176 : Covered ⟨⟨16384, 32768⟩, ⟨16384, 32768⟩, ⟨32768, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zx-y-z-xy-aaxyzxy-z-fyz-fz-exyzxfb-zb-yzb-zb-zxyz-eeyeexyzb---\
      yzxyz-eeyzeeexyzb---zxee-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box177 : Covered ⟨⟨0, 16384⟩, ⟨32768, 49152⟩, ⟨0, 32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box178 : Covered ⟨⟨0, 16384⟩, ⟨49152, 65536⟩, ⟨0, 16384⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xy-zxhy-zchxy-zchy-zhxccy-zxy-zxcy-zccxcy-zccy-zxy-zccyzcczxcy\
      c-xccxyczccyzcczxcccxy-zxcyccxcyccyz-x-czxyczccyc-xyc-yc-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box179 : Covered ⟨⟨0, 8192⟩, ⟨49152, 65536⟩, ⟨16384, 32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xy-z-xdhy-z-xggzxyz-hzhxhhyz-xcczxhyc-xyg-yg-xyzxhhxhyh--yz\
      xggxyg-yg--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box180 : Covered ⟨⟨8192, 16384⟩, ⟨49152, 65536⟩, ⟨16384, 32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xy-z-xgay-zggzxyzxccxcczxyc-yc-xyzc---yzxccxcczxyc-yc--xyzx\
      ggxgg-yzxgcg-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box181 : Covered ⟨⟨16384, 32768⟩, ⟨32768, 49152⟩, ⟨0, 32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-x-y-z-xgg".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box182 : Covered ⟨⟨16384, 24576⟩, ⟨49152, 57344⟩, ⟨0, 16384⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box183 : Covered ⟨⟨16384, 20480⟩, ⟨57344, 65536⟩, ⟨0, 8192⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "y-zxyzxccxcc-yzxy-cyczccxcycc-xyzcc-yzxccc-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box184 : Covered ⟨⟨20480, 24576⟩, ⟨57344, 65536⟩, ⟨0, 8192⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yzxy-z-x-cy-zxy-zccy-zccxcy-cxy-zccy-zxccczxyzxyzcc-yzcc-xyc-y\
      c--yzxyzxc-c--xyzcc---xyzxcyc-xcc--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box185 : Covered ⟨⟨16384, 24576⟩, ⟨57344, 65536⟩, ⟨8192, 16384⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xyzx-cxcczxyzcc-yzcc-xyc-yc-yzxy-cy-zccxcczxyzc----".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box186 : Covered ⟨⟨24576, 32768⟩, ⟨49152, 57344⟩, ⟨0, 16384⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zx-y-zx-y-zxy-zccy-zccxccxy-z-cy-zccxy-z-cy-zxccc".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box187 : Covered ⟨⟨24576, 28672⟩, ⟨57344, 65536⟩, ⟨0, 8192⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yzxy-zxyzcczxcccyzcc-xyczccyc-yzxy-z-cy-zccxcczxyzxccc-yzxc-c-\
      xyzcc--xyz-czxcccyzcczxyc--xc--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box188 : Covered ⟨⟨28672, 32768⟩, ⟨57344, 65536⟩, ⟨0, 8192⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yzxyzxy-zccyzcczxc-cxyccyczc--yzxyzcc--xyc---xyzxccc-yzxc-c--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box189 : Covered ⟨⟨24576, 32768⟩, ⟨57344, 65536⟩, ⟨8192, 16384⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xyzxyczccyc-xcc-yzxyc--xc--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box190 : Covered ⟨⟨16384, 32768⟩, ⟨49152, 65536⟩, ⟨16384, 32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xyzxy-z-cy-zccxygzccyggzxyzxccxcc-yzcc-xyzg---yzxy-zccyccxgczx\
      yzc----".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box191 : Covered ⟨⟨0, 16384⟩, ⟨32768, 49152⟩, ⟨32768, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xy-z-xyz-xddzxddxddyz-xddzxdaxddyz-x-y-z-azx-y-z-axyz-dzdxaayz\
      aazaa".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box192 : Covered ⟨⟨0, 16384⟩, ⟨32768, 49152⟩, ⟨49152, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xyzxyz-xeezxddxeeyz-xeezxddxee-zxyzxdd--yzxdd---yzxyzeezeeyzde\
      zd--zxyze--yzd---".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box193 : Covered ⟨⟨0, 16384⟩, ⟨49152, 65536⟩, ⟨32768, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyzxyz-xddzxhhxyd-yd-yz-xaazxiaxya-ya-xyzxdd--yzxdd---yzxyzaa\
      zxaaxa-yzaazg-xyzxaa--yza----".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box194 : Covered ⟨⟨16384, 32768⟩, ⟨32768, 65536⟩, ⟨32768, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yzxyz-xy-ayaazxy-ajxyaaayzx-axaazxaaaxyzxyeee--yzxd---zxyzxyjj\
      j--yzxg----".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box195 : Covered ⟨⟨32768, 49152⟩, ⟨0, 32768⟩, ⟨0, 32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "y-z-x-y-z-x-c".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box196 : Covered ⟨⟨49152, 57344⟩, ⟨0, 16384⟩, ⟨0, 16384⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box197 : Covered ⟨⟨57344, 61440⟩, ⟨0, 8192⟩, ⟨0, 8192⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box198 : Covered ⟨⟨61440, 65536⟩, ⟨0, 4096⟩, ⟨0, 4096⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "x-yzx-yzagzcgx-yzjx-ycczjx-ycczx-yzcczccx-yzcx-czcc".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box199 : Covered ⟨⟨61440, 65536⟩, ⟨0, 4096⟩, ⟨4096, 8192⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "x-yzx-yzx-yzaacx-yzcczcczx-yccx-yccx-yzx-yzcczccxyz-cz-cyzxc-x\
      c-zcczx-yzcccxyccyzcczcczx-yzx-cx-ycczcx-cx-yzx-yccxcycczxccxc\
      c".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box200 : Covered ⟨⟨61440, 65536⟩, ⟨4096, 8192⟩, ⟨0, 8192⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zx-yzx-yzcczccx-yzcczcczx-yzcczccx-yzcczccx-yzx-yzcczccx-yzccz\
      cczx-yzcccxy-cyzccc".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box201 : Covered ⟨⟨57344, 61440⟩, ⟨0, 8192⟩, ⟨8192, 16384⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box202 : Covered ⟨⟨61440, 63488⟩, ⟨0, 4096⟩, ⟨8192, 12288⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box203 : Covered ⟨⟨63488, 65536⟩, ⟨0, 2048⟩, ⟨8192, 12288⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zx-yzxyzcczcc-xyzx-cxcczcc-zxyzccc-xyzcczcc-xyz-x-yzchzccz-x-y\
      zcccyzxyzxc-xc-zch-xyzxc--zh--zxyzcczcc-xyzc-zc--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box204 : Covered ⟨⟨63488, 65536⟩, ⟨2048, 4096⟩, ⟨8192, 12288⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zx-yzxycc-xycc-zxc-xc-xyzx-yccx-ycczccyzxycc-xyh--zxc--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box205 : Covered ⟨⟨61440, 65536⟩, ⟨0, 4096⟩, ⟨12288, 16384⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xyz-x-yz-x-yz-hhz-x-hz-x-yz-hz-cyzxyzx-yzhhzccxyz-hhyzhhzhhzx-\
      yhhxhyhh-xyzxyzhhzcc-xyzhhzhh-zxh-xyhh--zxyzx-hxhhzhh-xyzhhzhh\
      -".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box206 : Covered ⟨⟨61440, 65536⟩, ⟨4096, 8192⟩, ⟨8192, 16384⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zx-yzxy-z-cyzcczccxyzcczccyzc-zc-zxyccyzcccxycc-xyz-x-yhczx-cx\
      -cyzxyzcczcc-xyzcch-zxycc-xycc-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box207 : Covered ⟨⟨57344, 61440⟩, ⟨8192, 16384⟩, ⟨0, 8192⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box208 : Covered ⟨⟨61440, 65536⟩, ⟨8192, 12288⟩, ⟨0, 8192⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zx-yzx-yzcczccx-yzcczcczxy-zccyzcczccxyccyzcczc-x-yzxy-cyccxcy\
      cczxyccyc-xc-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box209 : Covered ⟨⟨61440, 65536⟩, ⟨12288, 16384⟩, ⟨0, 8192⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxy-zx-y-cx-y-cyzxyzcczcc-xycc-zxyzcczcc-xycc-xyz-czccyzxc-xc-\
      zxc-xc-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box210 : Covered ⟨⟨57344, 65536⟩, ⟨8192, 16384⟩, ⟨8192, 16384⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xy-z-x-y-cyzxy-z-cyzxc-xc-zccxyzcczccyzxc--zc-zxyzcczccyzcc-xy\
      cc-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box211 : Covered ⟨⟨49152, 57344⟩, ⟨0, 16384⟩, ⟨16384, 32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-x-yz-x-yz-x-yzx-hxhhzccz-x-hz-x-yz-chz-x-yz-x-czcc".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box212 : Covered ⟨⟨57344, 61440⟩, ⟨0, 8192⟩, ⟨16384, 24576⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-x-yz-x-yzx-yhhxyhcyzhhhzhhzx-y-hx-yhhz-x-yzhhh".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box213 : Covered ⟨⟨61440, 65536⟩, ⟨0, 4096⟩, ⟨16384, 20480⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xyzx-yzx-yzhhhxyz-hhyzhhzchzx-hxhhxyz-x-yzchhz-x-hyzxyzhhh-xyz\
      h-h-zxh-xh-zx-yzhhhxyz-hhyzhhh-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box214 : Covered ⟨⟨61440, 65536⟩, ⟨0, 4096⟩, ⟨20480, 24576⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xyzxyzxyz-chyzhhhxyzchh-zxhhxh--xyzxyzh-h--zxh---zxyzhhh-xyzh-\
      h--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box215 : Covered ⟨⟨61440, 65536⟩, ⟨4096, 8192⟩, ⟨16384, 24576⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyzx-yhcxhhzhh-xyzxh--zh--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box216 : Covered ⟨⟨57344, 61440⟩, ⟨0, 4096⟩, ⟨24576, 32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyz-x-yz-x-hzhhz-x-hyzxyzx-yhcxhyhhzhhyzxyhh--zh-xyzxyhc-xyhh\
      -zhh-zxyhcyhhxyhh-xyzxyz-x-hz-hyzxhyhhxh-zhhxyzxhh-zh--zxhyhcx\
      h--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box217 : Covered ⟨⟨57344, 61440⟩, ⟨4096, 8192⟩, ⟨24576, 32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyz-hhyzhhhxyzhhh-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box218 : Covered ⟨⟨61440, 65536⟩, ⟨0, 8192⟩, ⟨24576, 32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box219 : Covered ⟨⟨57344, 65536⟩, ⟨8192, 16384⟩, ⟨16384, 32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyzx-yz-ccx-yhczx-chyzxyzcch-xyh--zxycc--xyzxhhhzcc-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box220 : Covered ⟨⟨49152, 57344⟩, ⟨16384, 32768⟩, ⟨0, 16384⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "y-zx-y-zx-y-zccx-yccx-yz-czcc".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box221 : Covered ⟨⟨57344, 65536⟩, ⟨16384, 24576⟩, ⟨0, 16384⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxy-zx-yz-czx-ycccx-yzcczccyzxyzx-yccx-ycczxy-cyczccxcycc-xyzc\
      czcc-zxyzxycc-xc-zxyc--xc--xyzcc--xyzx-y-cx-czx-ycccyzxycc-xc-\
      zxyc---".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box222 : Covered ⟨⟨57344, 65536⟩, ⟨24576, 32768⟩, ⟨0, 16384⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyzxy-zx-ccyzxcyc-czxycc-cxyccyzcczcczxyzxccczxc-c-xycc--xyzx\
      ccczxc-c-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box223 : Covered ⟨⟨49152, 65536⟩, ⟨16384, 32768⟩, ⟨16384, 32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xyzx-yz-ccxyhcycczxy-cyccxccyzxyzcczcc-xyh--zxyc---".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box224 : Covered ⟨⟨32768, 40960⟩, ⟨0, 16384⟩, ⟨32768, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "y-z-x-y-z-a".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box225 : Covered ⟨⟨40960, 49152⟩, ⟨0, 8192⟩, ⟨32768, 40960⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box226 : Covered ⟨⟨40960, 45056⟩, ⟨0, 4096⟩, ⟨40960, 45056⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box227 : Covered ⟨⟨40960, 45056⟩, ⟨0, 4096⟩, ⟨45056, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "x-yz-xyz-xyz-x-yz-eez-eyzx-yeexyzeeeyze-ezeez-xyeeyeeyzxyz-x-y\
      eez-eyzx-yz-eexyzeeeyze-ezeexyzxyeeyze-e-ze--zxeyeexyee-z-xyz-\
      eeyzeee".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box228 : Covered ⟨⟨40960, 45056⟩, ⟨4096, 8192⟩, ⟨40960, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-eeyz-ee".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box229 : Covered ⟨⟨45056, 47104⟩, ⟨0, 4096⟩, ⟨40960, 45056⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box230 : Covered ⟨⟨47104, 49152⟩, ⟨0, 2048⟩, ⟨40960, 43008⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box231 : Covered ⟨⟨47104, 48128⟩, ⟨0, 2048⟩, ⟨43008, 45056⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyz-x-yz-x-yggz-iz-x-yeeyzx-yz-iixyzx-ixyigyiiziiyzxii-zi-z\
      x-ixyieyiez-xyz-eeyzdee".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box232 : Covered ⟨⟨48128, 49152⟩, ⟨0, 2048⟩, ⟨43008, 45056⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yzxyz-x-yiiz-iyzx-yz-ddxyziiiyzi-zd-zixiixyzxyziiiyzi-i-zxii--\
      zxyidyzdddxyzd-d-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box233 : Covered ⟨⟨47104, 49152⟩, ⟨2048, 4096⟩, ⟨40960, 45056⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-eeyzdxd-e".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box234 : Covered ⟨⟨45056, 46080⟩, ⟨0, 2048⟩, ⟨45056, 47104⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyz-x-yz-eez-eyz-xyz-xeeeyzxeyeexyee-zeezexeez-xeyee".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box235 : Covered ⟨⟨46080, 47104⟩, ⟨0, 1024⟩, ⟨45056, 46080⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xy-z-x-eyzx-yz-x-ygez-exyz-xyz-eeyzexe-ez-eyzxygeyzgggxyzg-ze-\
      -zxeexe-zx-yeexyeeyee".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box236 : Covered ⟨⟨46080, 47104⟩, ⟨0, 1024⟩, ⟨46080, 47104⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xyzxyz-xyeeyeez-eyzxyeeyzeeexyze-e-zeexyzxyee--ze--zxeyeexyee-\
      yzxyzxyze-e--zxe----zxyee--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box237 : Covered ⟨⟨46080, 47104⟩, ⟨1024, 2048⟩, ⟨45056, 47104⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyeeyzeeexyze-e-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box238 : Covered ⟨⟨45056, 47104⟩, ⟨0, 2048⟩, ⟨47104, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xyzxyzxyzeeeyzxee-e-ze---zxyee---".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box239 : Covered ⟨⟨45056, 47104⟩, ⟨2048, 4096⟩, ⟨45056, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyz-eeyzeeexyze-e-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box240 : Covered ⟨⟨47104, 49152⟩, ⟨0, 4096⟩, ⟨45056, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yzxyzxyzxyzx-yggxyzgggyzg-gzgxeeyzxyzgggyzg-i-zxei--zxyeeyze-e\
      ---zxyze-e----zxyze-e--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box241 : Covered ⟨⟨45056, 49152⟩, ⟨4096, 8192⟩, ⟨40960, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxy-eyzeeexyzeeeyze-e".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box242 : Covered ⟨⟨40960, 49152⟩, ⟨8192, 16384⟩, ⟨32768, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zx-y-z-axyz-xeezaayzxddezdd".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box243 : Covered ⟨⟨32768, 36864⟩, ⟨0, 4096⟩, ⟨49152, 53248⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box244 : Covered ⟨⟨32768, 34816⟩, ⟨0, 4096⟩, ⟨53248, 57344⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyzx-yz-xbbz-bxyzb-byzb-bzx-yz-bbxbbyzxyz-xbbz-byzxyz-bbyzb\
      bbxb-zxbbb-zxyz-bbyzbbb-z-xyzx-bbzbbyzxbb-zb-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box245 : Covered ⟨⟨34816, 36864⟩, ⟨0, 2048⟩, ⟨53248, 55296⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xyz-xyz-x-yz-bfz-x-fyz-xyzfbfyzf-zb-z-xffz-xyffyffyzx-yz-x-yff\
      z-fxyzxyz-ffyz-ffxyzxf--zb--zfxf-yzxyzfffyzf-f-zf-zx-fxyffyff".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box246 : Covered ⟨⟨34816, 36864⟩, ⟨0, 2048⟩, ⟨55296, 57344⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xyzxyzxyzb-byzb-b-zb---zxyzb-b---".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box247 : Covered ⟨⟨34816, 36864⟩, ⟨2048, 4096⟩, ⟨53248, 57344⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyz-ffyzfffxyzb-zb--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box248 : Covered ⟨⟨32768, 36864⟩, ⟨4096, 8192⟩, ⟨49152, 57344⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyzx-fxybbfzfbyzfxf-f".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box249 : Covered ⟨⟨36864, 38912⟩, ⟨0, 4096⟩, ⟨49152, 53248⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-x-yz-xyz-ffyzfxfffz-xffz-x-yff".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box250 : Covered ⟨⟨38912, 40960⟩, ⟨0, 4096⟩, ⟨49152, 53248⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yzx-yz-x-yz-x-yz-ffz-fz-x-fxyzx-yz-xfyffz-fxyzxff-zf-yzxf--zf-\
      zx-fxffyzxyzx-yffxyffyffzffyzxyzfffyzf-f-zf--zxfyff-zx-yz-fexy\
      ffyzf-f".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box251 : Covered ⟨⟨36864, 40960⟩, ⟨0, 4096⟩, ⟨53248, 57344⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xyzxyzxyz-xyffyffz-fyzxffxyff-zff-zxff-yzxyzxff-zf---zxf---zxy\
      zf-fyzf-f--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box252 : Covered ⟨⟨36864, 40960⟩, ⟨4096, 8192⟩, ⟨49152, 57344⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyz-ffyzfffxyzf-f-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box253 : Covered ⟨⟨32768, 40960⟩, ⟨0, 8192⟩, ⟨57344, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box254 : Covered ⟨⟨32768, 40960⟩, ⟨8192, 16384⟩, ⟨49152, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyzx-fxffzefyzxffxf-ze--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box255 : Covered ⟨⟨40960, 41984⟩, ⟨0, 2048⟩, ⟨49152, 51200⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-xyz-xyz-ffyzfffz-fyzxyz-ffyzxffxf-zffxyzxf--f-zxffxf-z-xyff\
      yff".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box256 : Covered ⟨⟨41984, 43008⟩, ⟨0, 1024⟩, ⟨49152, 51200⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyz-xyz-x-yfez-fyzx-yeexyfeyze-ezefz-xffyzx-yz-xeyeez-exyzxye\
      eyze-e-ze-yzxyze-e--ze-zxeexyeeyeexyzxyzxyffyff-zf---zxf---".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box257 : Covered ⟨⟨41984, 43008⟩, ⟨1024, 2048⟩, ⟨49152, 51200⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyfeyzeeexyzf-f-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box258 : Covered ⟨⟨40960, 43008⟩, ⟨0, 2048⟩, ⟨51200, 53248⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box259 : Covered ⟨⟨40960, 43008⟩, ⟨2048, 4096⟩, ⟨49152, 53248⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyz-feyzefe-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box260 : Covered ⟨⟨43008, 45056⟩, ⟨0, 4096⟩, ⟨49152, 53248⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yzxyzxyzxyzxeexyee-zeeyzxe--ze--zxee---zxyze-e----zxyze-e--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box261 : Covered ⟨⟨40960, 45056⟩, ⟨0, 4096⟩, ⟨53248, 57344⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box262 : Covered ⟨⟨40960, 45056⟩, ⟨4096, 8192⟩, ⟨49152, 57344⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyzf-fyzxe----".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box263 : Covered ⟨⟨45056, 49152⟩, ⟨0, 8192⟩, ⟨49152, 57344⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box264 : Covered ⟨⟨40960, 49152⟩, ⟨0, 8192⟩, ⟨57344, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box265 : Covered ⟨⟨40960, 49152⟩, ⟨8192, 16384⟩, ⟨49152, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyzxe--ze---".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box266 : Covered ⟨⟨32768, 49152⟩, ⟨16384, 32768⟩, ⟨32768, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyz-xy-ayaazx-axaayzxy-aydaxyaaydaziaxyzxyedyea-ze--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box267 : Covered ⟨⟨49152, 53248⟩, ⟨0, 4096⟩, ⟨32768, 36864⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box268 : Covered ⟨⟨49152, 51200⟩, ⟨0, 4096⟩, ⟨36864, 40960⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yz-x-yz-x-yz-x-ddz-x-dz-x-ydd".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box269 : Covered ⟨⟨51200, 53248⟩, ⟨0, 2048⟩, ⟨36864, 38912⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "x-yz-xyz-x-yddz-dyzx-yz-ccxyzdddyzd-dzddz-xdydd".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box270 : Covered ⟨⟨51200, 53248⟩, ⟨0, 2048⟩, ⟨38912, 40960⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xyzx-yz-xyddyddz-dxyzx-yddxyddyddzddyzxydd--zd-zx-dxdyddyzxyzx\
      yddyzdddxyzd-d-zdd--zxydd--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box271 : Covered ⟨⟨51200, 53248⟩, ⟨2048, 4096⟩, ⟨36864, 40960⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zx-yz-ddxyzdddyzd-d".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box272 : Covered ⟨⟨49152, 53248⟩, ⟨4096, 8192⟩, ⟨32768, 40960⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "z-xyz-ddyzddd".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box273 : Covered ⟨⟨53248, 57344⟩, ⟨0, 4096⟩, ⟨32768, 36864⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xyz-xyz-x-yz-ccz-x-cyzx-yzcccxyzcxcccyzc-zc-zx-cxycchz-xyz-ccy\
      zcccyzxyzx-yccxyccycczccyzxh--zh-xyzxyzc-c--zxc---zxyccyhcxyzc\
      -c-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box274 : Covered ⟨⟨53248, 57344⟩, ⟨0, 4096⟩, ⟨36864, 40960⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xyzxyzxyz-xyccyccz-dyzxccxycc-zcxc-xyzxyzccc--zxc---zxyccyccxy\
      zc-d---zxyzddd---".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box275 : Covered ⟨⟨53248, 57344⟩, ⟨4096, 8192⟩, ⟨32768, 40960⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyzdddyzhhhxyzxd--d-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box276 : Covered ⟨⟨49152, 51200⟩, ⟨0, 2048⟩, ⟨40960, 45056⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyz-xyz-x-yddz-dyzxddxydd-zddz-xyddyddyzxyz-xdddyzxdyddxydd-z\
      ddxyzxd--zd--zxddxydd-xyzxyzxyzdddyzd-d-zxdd---zxyzd-d---".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box277 : Covered ⟨⟨49152, 51200⟩, ⟨2048, 4096⟩, ⟨40960, 45056⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyz-ddyzdddxyzd-d-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box278 : Covered ⟨⟨51200, 53248⟩, ⟨0, 4096⟩, ⟨40960, 45056⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box279 : Covered ⟨⟨49152, 53248⟩, ⟨0, 4096⟩, ⟨45056, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box280 : Covered ⟨⟨49152, 53248⟩, ⟨4096, 8192⟩, ⟨40960, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyzdxd-d--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box281 : Covered ⟨⟨53248, 57344⟩, ⟨0, 8192⟩, ⟨40960, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box282 : Covered ⟨⟨49152, 57344⟩, ⟨8192, 16384⟩, ⟨32768, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyzx-dxddzcdyzxhhxd-zc-xyzxd--zd--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box283 : Covered ⟨⟨57344, 65536⟩, ⟨0, 16384⟩, ⟨32768, 49152⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box284 : Covered ⟨⟨49152, 65536⟩, ⟨0, 16384⟩, ⟨49152, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box285 : Covered ⟨⟨49152, 65536⟩, ⟨16384, 32768⟩, ⟨32768, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxyzxydah-zc---".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box286 : Covered ⟨⟨32768, 49152⟩, ⟨32768, 49152⟩, ⟨0, 32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "zxy-z-x-y-z-cyz-x-y-z-czxy-zx-y-zxcccxy-cyccyzx-y-zxcccxcycczx\
      yzxccczxyc--cyzxc-c-xyccyc-xyz-czccyzcczccxyz-x-czxccgyzxccczx\
      ccc".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box287 : Covered ⟨⟨32768, 36864⟩, ⟨49152, 57344⟩, ⟨0, 8192⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "y-zxy-zxyzcczccyzcc-xcyc-yzxy-zccyczccxcczxyzcc--xyc--xyzcczcc\
      yzcczxc--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box288 : Covered ⟨⟨36864, 40960⟩, ⟨49152, 57344⟩, ⟨0, 8192⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yzxy-zx-y-ccyzx-cczxyccyc-xccxy-zccyczcczxyzxyzcc-yzcc-xcc--xy\
      zcc--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box289 : Covered ⟨⟨32768, 40960⟩, ⟨49152, 57344⟩, ⟨8192, 16384⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xyzcczxcccyzxccczxyc---".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box290 : Covered ⟨⟨32768, 40960⟩, ⟨57344, 65536⟩, ⟨0, 16384⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "-".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box291 : Covered ⟨⟨40960, 49152⟩, ⟨49152, 65536⟩, ⟨0, 16384⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yzxyzxyzxcyccc-yzxyc--xc--xyc-yzc----xyzxc-c---".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box292 : Covered ⟨⟨32768, 49152⟩, ⟨49152, 65536⟩, ⟨16384, 32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xyzxycccc--".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box293 : Covered ⟨⟨49152, 65536⟩, ⟨32768, 65536⟩, ⟨0, 32768⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "yzxyzxy-zxy-zccyzcczxcccxcyccyzxy-zccyzxccczxc-cxyccycczxyzxc-\
      c--xyc--xyzcczccyzcczc-zxyzxyzcczxc-c-xycc---xyzcc---xyzxccc--\
      -".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Reduce the integer tests in this subtree in the kernel.
private theorem box294 : Covered ⟨⟨32768, 65536⟩, ⟨32768, 65536⟩, ⟨32768, 65536⟩⟩ :=
  covered_of_replay (n := 50) (rest := []) (input :=
    "xyzxyziaza-yza-----".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- Combine the checked subtrees into a single cover.
theorem covered : Covered root :=
    (.split _ 'y' (.split _ 'z' (.split _ 'x' (.split _ 'y' box0 (.split _ 'z' (.split _ 'x'
    (.split _ 'y' box1 box2) box3) box4)) box5) (.split _ 'x' (.split _ 'y' box6 (.split _ 'z'
    box7 (.split _ 'x' (.split _ 'y' box8 (.split _ 'z' box9 (.split _ 'x' (.split _ 'y' box10
    (.split _ 'z' box11 (.split _ 'x' (.split _ 'y' box12 (.split _ 'z' box13 (.split _ 'x'
    (.split _ 'y' box14 (.split _ 'z' box15 (.split _ 'x' box16 box17))) (.split _ 'y' box18
    (.split _ 'z' box19 (.split _ 'x' box20 box21)))))) (.split _ 'y' box22 (.split _ 'z'
    box23 (.split _ 'x' (.split _ 'y' box24 (.split _ 'z' box25 (.split _ 'x' box26 box27)))
    box28)))))) (.split _ 'y' box29 (.split _ 'z' box30 (.split _ 'x' (.split _ 'y' box31
    (.split _ 'z' box32 (.split _ 'x' box33 box34))) box35)))))) (.split _ 'y' box36 (.split _
    'z' box37 (.split _ 'x' box38 box39)))))) (.split _ 'y' box40 (.split _ 'z' (.split _ 'x'
    box41 (.split _ 'y' box42 (.split _ 'z' (.split _ 'x' box43 (.split _ 'y' box44 (.split _
    'z' box45 box46))) (.split _ 'x' box47 (.split _ 'y' box48 (.split _ 'z' box49 box50))))))
    (.split _ 'x' (.split _ 'y' box51 (.split _ 'z' (.split _ 'x' box52 (.split _ 'y' box53
    (.split _ 'z' box54 (.split _ 'x' box55 (.split _ 'y' box56 (.split _ 'z' box57 (.split _
    'x' box58 box59))))))) (.split _ 'x' (.split _ 'y' box60 (.split _ 'z' (.split _ 'x' box61
    box62) box63)) (.split _ 'y' box64 (.split _ 'z' (.split _ 'x' (.split _ 'y' box65 (.split
    _ 'z' box66 box67)) box68) box69))))) (.split _ 'y' box70 (.split _ 'z' (.split _ 'x'
    (.split _ 'y' box71 (.split _ 'z' (.split _ 'x' box72 box73) box74)) box75) box76)))))))
    (.split _ 'z' (.split _ 'x' (.split _ 'y' box77 box78) (.split _ 'y' (.split _ 'z' box79
    (.split _ 'x' box80 box81)) (.split _ 'z' box82 (.split _ 'x' box83 box84)))) (.split _
    'x' (.split _ 'y' (.split _ 'z' box85 (.split _ 'x' (.split _ 'y' (.split _ 'z' box86
    (.split _ 'x' (.split _ 'y' (.split _ 'z' box87 (.split _ 'x' (.split _ 'y' (.split _ 'z'
    box88 (.split _ 'x' (.split _ 'y' (.split _ 'z' box89 (.split _ 'x' (.split _ 'y' (.split
    _ 'z' box90 (.split _ 'x' box91 (.split _ 'y' (.split _ 'z' box92 (.split _ 'x' box93
    box94)) box95))) box96) (.split _ 'y' (.split _ 'z' box97 (.split _ 'x' (.split _ 'y'
    (.split _ 'z' box98 (.split _ 'x' box99 box100)) box101) (.split _ 'y' (.split _ 'z'
    box102 (.split _ 'x' box103 box104)) box105))) box106))) (.split _ 'z' box107 (.split _
    'x' box108 box109))) (.split _ 'y' (.split _ 'z' box110 (.split _ 'x' (.split _ 'y'
    (.split _ 'z' box111 (.split _ 'x' (.split _ 'y' (.split _ 'z' box112 (.split _ 'x' box113
    box114)) box115) (.split _ 'y' box116 box117))) box118) (.split _ 'y' (.split _ 'z' box119
    (.split _ 'x' (.split _ 'y' box120 box121) (.split _ 'y' box122 box123))) box124)))
    box125))) (.split _ 'z' box126 (.split _ 'x' box127 box128))) (.split _ 'y' (.split _ 'z'
    box129 (.split _ 'x' (.split _ 'y' (.split _ 'z' box130 (.split _ 'x' (.split _ 'y'
    (.split _ 'z' box131 (.split _ 'x' box132 box133)) box134) (.split _ 'y' (.split _ 'z'
    box135 (.split _ 'x' box136 box137)) box138))) box139) (.split _ 'y' (.split _ 'z' box140
    (.split _ 'x' (.split _ 'y' box141 box142) (.split _ 'y' box143 box144))) box145)))
    box146))) box147) (.split _ 'y' (.split _ 'z' box148 (.split _ 'x' (.split _ 'y' (.split _
    'z' box149 (.split _ 'x' (.split _ 'y' (.split _ 'z' box150 (.split _ 'x' box151 box152))
    box153) (.split _ 'y' (.split _ 'z' box154 (.split _ 'x' box155 box156)) box157))) box158)
    (.split _ 'y' (.split _ 'z' box159 (.split _ 'x' box160 box161)) box162))) box163)))
    (.split _ 'z' box164 (.split _ 'x' box165 box166))) (.split _ 'y' (.split _ 'z' box167
    (.split _ 'x' (.split _ 'y' (.split _ 'z' box168 (.split _ 'x' box169 box170)) box171)
    (.split _ 'y' (.split _ 'z' box172 (.split _ 'x' box173 box174)) box175))) box176)))
    (.split _ 'z' (.split _ 'x' (.split _ 'y' box177 (.split _ 'z' box178 (.split _ 'x' box179
    box180))) (.split _ 'y' box181 (.split _ 'z' (.split _ 'x' (.split _ 'y' box182 (.split _
    'z' (.split _ 'x' box183 box184) box185)) (.split _ 'y' box186 (.split _ 'z' (.split _ 'x'
    box187 box188) box189))) box190))) (.split _ 'x' (.split _ 'y' (.split _ 'z' box191
    box192) box193) box194))) (.split _ 'y' (.split _ 'z' (.split _ 'x' box195 (.split _ 'y'
    (.split _ 'z' (.split _ 'x' box196 (.split _ 'y' (.split _ 'z' (.split _ 'x' box197
    (.split _ 'y' (.split _ 'z' box198 box199) box200)) (.split _ 'x' box201 (.split _ 'y'
    (.split _ 'z' (.split _ 'x' box202 (.split _ 'y' box203 box204)) box205) box206))) (.split
    _ 'z' (.split _ 'x' box207 (.split _ 'y' box208 box209)) box210))) (.split _ 'x' box211
    (.split _ 'y' (.split _ 'z' (.split _ 'x' box212 (.split _ 'y' (.split _ 'z' box213
    box214) box215)) (.split _ 'x' (.split _ 'y' box216 box217) box218)) box219))) (.split _
    'z' (.split _ 'x' box220 (.split _ 'y' box221 box222)) box223))) (.split _ 'x' (.split _
    'y' (.split _ 'z' (.split _ 'x' box224 (.split _ 'y' (.split _ 'z' box225 (.split _ 'x'
    (.split _ 'y' (.split _ 'z' box226 box227) box228) (.split _ 'y' (.split _ 'z' (.split _
    'x' box229 (.split _ 'y' (.split _ 'z' box230 (.split _ 'x' box231 box232)) box233))
    (.split _ 'x' (.split _ 'y' (.split _ 'z' (.split _ 'x' box234 (.split _ 'y' (.split _ 'z'
    box235 box236) box237)) box238) box239) box240)) box241))) box242)) (.split _ 'x' (.split
    _ 'y' (.split _ 'z' (.split _ 'x' (.split _ 'y' (.split _ 'z' box243 (.split _ 'x' box244
    (.split _ 'y' (.split _ 'z' box245 box246) box247))) box248) (.split _ 'y' (.split _ 'z'
    (.split _ 'x' box249 box250) box251) box252)) box253) box254) (.split _ 'y' (.split _ 'z'
    (.split _ 'x' (.split _ 'y' (.split _ 'z' (.split _ 'x' (.split _ 'y' (.split _ 'z'
    (.split _ 'x' box255 (.split _ 'y' box256 box257)) box258) box259) box260) box261) box262)
    box263) box264) box265))) box266) (.split _ 'y' (.split _ 'z' (.split _ 'x' (.split _ 'y'
    (.split _ 'z' (.split _ 'x' (.split _ 'y' (.split _ 'z' box267 (.split _ 'x' box268
    (.split _ 'y' (.split _ 'z' box269 box270) box271))) box272) (.split _ 'y' (.split _ 'z'
    box273 box274) box275)) (.split _ 'x' (.split _ 'y' (.split _ 'z' (.split _ 'x' (.split _
    'y' box276 box277) box278) box279) box280) box281)) box282) box283) box284) box285)))
    (.split _ 'z' (.split _ 'x' (.split _ 'y' box286 (.split _ 'z' (.split _ 'x' (.split _ 'y'
    (.split _ 'z' (.split _ 'x' box287 box288) box289) box290) box291) box292)) box293)
    box294)))))

end SquarePacking.CubePacking.Seventeen.Patch.Triangle
