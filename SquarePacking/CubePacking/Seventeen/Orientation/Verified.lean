module

public import SquarePacking.CubePacking.Seventeen.Orientation.Test

/-! # A checked subdivision of the orientation parameters

Regenerate the bisections with verification/seventeen_orientation.py.
-/

public section
namespace SquarePacking.CubePacking.Seventeen.Orientation

set_option maxRecDepth 10000

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box0 : Covered ⟨0, 16384, 0, 32768, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "cbc.c..bc.cb..b.c..chhb.h....cbc.b.c..bc.b.c..hch.hh.c...cb..b\
      ...bcb...hcb.c..b...cbc..cb.b.c..b..hbc..cb..b...".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box1 : Covered ⟨16384, 20480, 0, 8192, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "bhc.h.bh.h..h.h..hhc.b....hh.c.bh..h..hhc.b....".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box2 : Covered ⟨16384, 20480, 8192, 16384, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "bchbhbh...cbh..h..c..hb..chh..c..b.c..b..chbc..cb....b.c..chhb\
      h...bch.c..hbh..h...ch.h..bc..hh...b.c..hcbcb.h..b..hb..b.c..b\
      c..cb...c..".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box3 : Covered ⟨20480, 22528, 0, 16384, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "chh.h.b..hc.b...chhb..bhh.b..ch..c..hb..ch..b..hhbc..c....hbch\
      h..hbh..h...cb..b..ch.bc..ch...hbh...b.c..c..".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box4 : Covered ⟨22528, 24576, 0, 16384, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "chh.b..hhb....chhb..hbh..h..bc.b.h..c.h.h..hhbc..c....hhbc.b..\
      bh...bcbch...hh...hcb..b...chh.b..b..bc..cc...b..".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box5 : Covered ⟨16384, 24576, 16384, 32768, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "cbcbcb...hcb..b...b.c..cbhcbc..cb...b...hcbcb..b..chb..b..b..b\
      c..cb...c..bc..cb...cb.b.c..b..".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box6 : Covered ⟨24576, 26624, 0, 16384, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "chh.h..hhh....chh.hb..bh.b..h.c..hhbc..c....hhh.bh...bchb..b.h\
      ..bcc...hc.h...chh..bh..h..hhh..bh..h..b..hhbc..c....".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box7 : Covered ⟨26624, 28672, 0, 16384, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "chbh...hhc....hhc.b..chb..bh..h..hbch..h.b..h.bc...bchh..c..hb\
      h..h...ch.c..bc..c..hhcbc..c..bc..c....".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box8 : Covered ⟨28672, 32768, 0, 16384, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "bhcb..hbh...chh..bh...hbh.c..bh...bch.h..bc..h..ch..hb..b..hch\
      ..hcbh..h..bc..c....hch..hb..hc.bh..h..cb..bch..hh..b.h..hc..c\
      .b..hch..hcbh..h..bc..ch.....".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box9 : Covered ⟨24576, 28672, 16384, 24576, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "cbhcbhbh...cb...hb..hcb.h..b...bcb..b..chb...b..c..hchbh...bch\
      h.b...b.c..bhh.c...hh.c...bhh.bh...cb...hb..hcb.h..b...c..bhcb\
      c..cb...b...hcbcb..b..chb...b..bc..c...".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box10 : Covered ⟨28672, 32768, 16384, 20480, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "bhhh.bbh...c..bchhh..bh..h..cb...chhh..b...b.c..chh.b..bc..c..\
      chh.b...hbh..h...cb...hhh.bh...bchh.b..bc..ch...hhc..bc..c.h..\
      cb...hcb..h.bh..h..cbch...hh...bc..c..hhbc..c....".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box11 : Covered ⟨28672, 32768, 20480, 24576, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "bhcbhh.bh...cb...hbh...hcb..b...bcb...chb...b..c..hchh.bh...bc\
      hbh..h...b..chh.b.h...hbh..h...bhh.bh...cb...hbh...hcb..b...c.\
      .".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box12 : Covered ⟨24576, 32768, 24576, 32768, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "bcbc..cb...b.c..cbhcbc..c..b...hcbcb...cb.h..b..b.c...bc..cb..\
      .".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box13 : Covered ⟨0, 32768, 32768, 65536, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "ccbcb...bhcb..b...cb.b..b..b.cb.b..b..cb...".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box14 : Covered ⟨32768, 36864, 0, 16384, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "hhc.bc..c..cb..bhc.bh...ch..bhc..bc...h.h..hc.b..ch..bh.c..h..\
      hbch..hcc.b..bhc.c...hc.h....ch..hch..bch..c..hh..c....".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box15 : Covered ⟨36864, 40960, 0, 16384, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "hhc.b..bc.hb..c.bh..h..c.hb..c.bh...hbch..hch..bhc..c..h.c...c\
      h..hch..bh.c..h....".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box16 : Covered ⟨32768, 34816, 16384, 20480, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "hhb..hbch..h.b..ch..h.c..bchb..bh..h..bc..ch...chh..bh..h..bch\
      ...hh.c...hhbc..c....".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box17 : Covered ⟨32768, 34816, 20480, 24576, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "hhh.bc.h..c..cbchh.b..b..hhh..b...hhh..bc.h..h..cb..b..bchbh..\
      h...b..chhh..b...hbh..h...b.c..".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box18 : Covered ⟨34816, 36864, 16384, 20480, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "hhb..hbc.b..c.h..bchh..bh...hbh..h..bc..c..ch.h..hb..bh..h..hh\
      bcc...cc.....".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box19 : Covered ⟨34816, 36864, 20480, 24576, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "hhh.bc..h..cbhh.bh...bc..cc...hh.b..bcc...hc.h...bchh.bh...b..\
      hh.b...hhh..bc.h..c..hcb..b...hhbc..c....".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box20 : Covered ⟨36864, 38912, 16384, 24576, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "hhcc..bh...chbbh...h..bhc.h..ch..bh..h..hb..c.bh...hbcbh...h.b\
      h..h..ch..h.b..bchbh.c..h..cb...cb.c..b..chbh...bc..h..bcc...c\
      h...hhcbcc..c..cb..c..bc..c....".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box21 : Covered ⟨38912, 40960, 16384, 24576, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "hhc.b..chbh...bhc..c.h..hc..bc...hbhc..c.h..c.h..bchb..bh..h..\
      bhc.h...hh..c..chh..bh..h..hbh..h..bc..c..hhcbcb.h..c..ch..b..\
      bcc...cc.....".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box22 : Covered ⟨32768, 36864, 24576, 32768, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "cbhcbhh.bh...cb...hb..cb...bcb...cb.h..b..c..hchh.bh...bhcb.h.\
      .b...chh.b...b.c..bhbh...c..hc..cb...c..bhcb.c..b...hcbc..cb..\
      .b.c...".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box23 : Covered ⟨36864, 40960, 24576, 28672, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "bhhh.bc..c..cbchh.bh....hh.b...hhh..bc..h..cb...bhcb.h..b...ch\
      h.b...b..b..hhh.bh...cbhh.bh...cb..b..hh.c..chbh....b..bchh.b.\
      ..hh.h...hh.bh..h..b.c..cb...".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box24 : Covered ⟨36864, 40960, 28672, 32768, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "bhcbhc..c..hh..cb...bc..ch....hchb..bcb...hhh..ch....bh.c..h.c\
      ..c..".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box25 : Covered ⟨40960, 45056, 0, 16384, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "hhb..bc.hc..c.b..c.hc..b..hbch..hc.bh..h...ch..hc.bh..h....".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box26 : Covered ⟨40960, 45056, 16384, 24576, 0, 32768⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "hbc.c..c..bhcb..bc.h..c..cbh.c..h.c..bhc.b..cb..bh..h..hc.h..c\
      h..bh..h..hch..bh..h..cbh..h..bhc..ch..bh...hc..c.h..".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box27 : Covered ⟨40960, 45056, 16384, 24576, 32768, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "hbhcbhc.h..c..hbc...c..bcc...hcb..c....hcbhc..c..hc..c..bhcb..\
      c...hch..b.....".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box28 : Covered ⟨40960, 45056, 24576, 28672, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "bhhb..hbcbh...h.b..ch..bh...bcbhc.h...hh...cb..b..chbh...bc..h\
      ..cb.h..b..hhhbc..c.....hhc..hbh.c..c.h..bchh..bh..h..bch...hh\
      ...chh..bh..h..hb..b.h..hhhbc..cc......".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box29 : Covered ⟨40960, 45056, 28672, 32768, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "bhhh.bh...cbchbh....b.c..hh.b..c..bcb...hh.c...c..hhc..chbbh..\
      .h..bcb...cb..b..bhh.c...hbh...c..b..".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box30 : Covered ⟨45056, 49152, 0, 16384, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "hhb..bc.h.h..h.h..hhbc.c.h..hc...hb....".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box31 : Covered ⟨45056, 49152, 16384, 24576, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "hhbc..h..bhch..b..cbh..h..bh.c.h..h.c..hc.h..cb..bh.c..h..hbhc\
      bh..h..bhch..h...hc.h....hcbh..h..bhh...hc.....".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box32 : Covered ⟨45056, 47104, 24576, 32768, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "chhh..hbc..h..bhc.h..cb..bh..h..hc..ch..bh...hhhbcc...cb......\
      hhc..hbh.c..c..cbhb..c..hh..b..bc..ch...b..".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box33 : Covered ⟨47104, 49152, 24576, 32768, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "hhc..chbh...bhc..c.h..h.c..hbc..h..bch.b..hh..c..ch.h..h.h..hh\
      cbhch..c...hch..h...hbc..c.....".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box34 : Covered ⟨49152, 53248, 0, 32768, 0, 32768⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "cbh.h.h..h.h.c..hcb..bc..c..cbhb..ch..bh..h..hc..bc..c..bhcc..\
      b..cbh.c..h..bhc..c.h..h.c..hch..h..cbh..h..bc.h..h..".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box35 : Covered ⟨49152, 53248, 0, 32768, 32768, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "chhbh..h..bc....hcbhchc...bh..h...hch..bh..h..c..bhcbhh...hc..\
      .hbc..c....hcbh..h..hbc..c.....".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box36 : Covered ⟨53248, 57344, 0, 32768, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "hcbh.h..h.h..hbc..c..bchc..bc...hc..cb..bh...ch.h..hc..bc..c..\
      hcbhh...hc...bchbh..c..c..hcbh..h..bh..h...chh..h..hbh.c..h..c\
      ..c..".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box37 : Covered ⟨57344, 61440, 0, 32768, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "hcbh.h..h.h..bhc..ch.c..hc..bc...hc..ch.c..h.c..hcbh..hc...bhc\
      h..bc..c..ch..b..hch..bc...ch..bc..c..b.c..".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box38 : Covered ⟨61440, 65536, 0, 32768, 0, 32768⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "bhc.c..cb.h..bh.c..h.c..bhc..hc.c..c.c..hbc..b.b.chc..b.h...bh\
      c..c..hb.b.chc..c...bc..b.hc..c..".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box39 : Covered ⟨61440, 65536, 0, 32768, 32768, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "hbhch..bc..c..ch..bh..h..bhc.c..c.h..hbh..bc..hb.c..b..bh..bc.\
      .hc..c..bb.c..bhhc....hbh..hb..b..b..".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box40 : Covered ⟨32768, 40960, 32768, 49152, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "cbchbc..c...b..cbcb...hcbc..h..b...b.c..cbb..b..b..".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box41 : Covered ⟨40960, 49152, 32768, 49152, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "cbcbhchb..b.c..b.h...hhc..cbc..cb...b...hbc..ch....cbhhc..cbhh\
      ...hh...bc..c...hh.chb..bc..h..bh..h..c..bhch.b..h...hh.cb....\
      cbc..hbc..c...hbb..cb....".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box42 : Covered ⟨49152, 57344, 32768, 40960, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "bcbhh.hbh...cbh..h..b.h..c..hh.hc..bh.c..c..b..bhh.chh..b..h..\
      .hh.hh..cb..h...bhh.ch.bh..h..h.bh..h..hhcb.h..c....hh.hc..cb.\
      .c..hhcbh..h..b....".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box43 : Covered ⟨49152, 57344, 40960, 49152, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "bcbcb...hh.ch....hbh..ch....cbhh.h.c...hh.h.b...bcb.c...hh.ch.\
      ...".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box44 : Covered ⟨57344, 65536, 32768, 40960, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "bhbh.hc..ch...h.h.c..bhchbh....hbh.....hhbc..c..b.c...hbh.b..b\
      h..b.b.h..bhhb..bc..c...hbh.c..hb.c..b.h..b.b.hh...".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box45 : Covered ⟨57344, 65536, 40960, 49152, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "bchbbh...b..hbb..b.h...bhbh....hh..c..hbbh...b.b..bhhb..cb....\
      hbh.c..bh..h..b.b.b.h..".toList) (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- The kernel reduces every integer test in this block.
private theorem box46 : Covered ⟨32768, 65536, 49152, 65536, 0, 65536⟩ :=
  covered_of_replay (n := 30) (rest := []) (input :=
    "cbcb.b..b..bcbb..cb...b..bcbch...h..b..hb.h..bcc...bc..hh...bc\
      ..bc.b..cb.b..b..".toList) (by decide +kernel)

theorem covered : Covered root :=
    (.split _ 'b' (.split _ 'c' (.split _ 'b' box0 (.split _ 'b' (.split _ 'c' (.split _ 'b'
    (.split _ 'c' box1 box2) (.split _ 'b' box3 box4)) box5) (.split _ 'c' (.split _ 'b'
    (.split _ 'b' box6 box7) box8) (.split _ 'c' (.split _ 'b' box9 (.split _ 'c' box10
    box11)) box12)))) box13) (.split _ 'c' (.split _ 'b' (.split _ 'b' (.split _ 'c' (.split _
    'b' box14 box15) (.split _ 'c' (.split _ 'b' (.split _ 'b' (.split _ 'c' box16 box17)
    (.split _ 'c' box18 box19)) (.split _ 'b' box20 box21)) (.split _ 'b' box22 (.split _ 'c'
    box23 box24)))) (.split _ 'b' (.split _ 'c' box25 (.split _ 'c' (.split _ 'h' box26 box27)
    (.split _ 'c' box28 box29))) (.split _ 'c' box30 (.split _ 'c' box31 (.split _ 'b' box32
    box33))))) (.split _ 'b' (.split _ 'b' (.split _ 'h' box34 box35) box36) (.split _ 'b'
    box37 (.split _ 'h' box38 box39)))) (.split _ 'c' (.split _ 'b' (.split _ 'b' box40 box41)
    (.split _ 'b' (.split _ 'c' box42 box43) (.split _ 'c' box44 box45))) box46)))

end SquarePacking.CubePacking.Seventeen.Orientation
