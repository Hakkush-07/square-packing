module

public import SquarePacking.CubePacking.SixFaceCertificate

/-! # One-plane orientation certificate

The strings give a preorder traversal of the four dyadic children. Each
terminal symbol is checked by exact arithmetic in the Lean kernel.
-/

@[expose] public section

namespace SquarePacking.CubePacking.SixFace

set_option maxRecDepth 10000

private theorem box_0_0_4 : Covered .onePlane ⟨0, 0, 4⟩ :=
  covered_of_replay (n := 10) (input := "+N+OONO+NNFF+FFFF".toList)
    (rest := []) (by decide +kernel)

private theorem box_0_1_4 : Covered .onePlane ⟨0, 1, 4⟩ :=
  covered_of_replay (n := 10) (input := "+OO+OOFOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_1_0_4 : Covered .onePlane ⟨1, 0, 4⟩ :=
  covered_of_replay (n := 10) (input :=
      "++FFFF+FF+FFFF+FFF+DDDD++FFAA+FFAA+AAAA+AAAA++FAAA++DDAD+DDDD+ADAA+DDDD+\
       Aĵĵĵ+Ĵ+ADADĵ+AAAA".toList)
    (rest := []) (by decide +kernel)

private theorem box_2_2_8 : Covered .onePlane ⟨2, 2, 8⟩ :=
  covered_of_replay (n := 9) (input :=
      "++FFF+DDDD+OO+OODOO++DDDD+DDDD+DDDD+DDDD++DDDD+OODO+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_2_3_8 : Covered .onePlane ⟨2, 3, 8⟩ :=
  covered_of_replay (n := 9) (input := "+OO+OO+OODOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_6_4_16 : Covered .onePlane ⟨6, 4, 16⟩ :=
  covered_of_replay (n := 8) (input := "++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_6_5_16 : Covered .onePlane ⟨6, 5, 16⟩ :=
  covered_of_replay (n := 8) (input := "++DDDD+DDD+DDDD+DDD+DDDD++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_7_4_16 : Covered .onePlane ⟨7, 4, 16⟩ :=
  covered_of_replay (n := 8) (input := "++DDDD+DDDD+DDAD+D+DDDD+DDDDĲ".toList)
    (rest := []) (by decide +kernel)

private theorem box_7_5_16 : Covered .onePlane ⟨7, 5, 16⟩ :=
  covered_of_replay (n := 8) (input :=
      "++D+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+\
       DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_6_6_16 : Covered .onePlane ⟨6, 6, 16⟩ :=
  covered_of_replay (n := 8) (input :=
      "+++DDDD+OODO+DDDD+DDDD+OO+OODOO++DDDD+DDDD+DDDD+DDDD++DDDD+OODO+DDDD+DDD\
       +DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_6_7_16 : Covered .onePlane ⟨6, 7, 16⟩ :=
  covered_of_replay (n := 8) (input := "+OO+OO+OO+OODOOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_14_12_32 : Covered .onePlane ⟨14, 12, 32⟩ :=
  covered_of_replay (n := 7) (input := "++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_14_13_32 : Covered .onePlane ⟨14, 13, 32⟩ :=
  covered_of_replay (n := 7) (input :=
      "++DDDD+D+DDDD+DDDD+DDDD+D+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_15_12_32 : Covered .onePlane ⟨15, 12, 32⟩ :=
  covered_of_replay (n := 7) (input := "++DDDD+D+DDDDD+DDDD+DDD+DDDD++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_15_13_32 : Covered .onePlane ⟨15, 13, 32⟩ :=
  covered_of_replay (n := 7) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+D\
       DDD+DDDD+DDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_14_14_32 : Covered .onePlane ⟨14, 14, 32⟩ :=
  covered_of_replay (n := 7) (input :=
      "+++DDDD+OODO+DDDD+DDDD+OO+OODOO++DDDD+DDDD+DDDD+DDDD++DDDD+OODO+DDDD+D+O\
       ODO+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_14_15_32 : Covered .onePlane ⟨14, 15, 32⟩ :=
  covered_of_replay (n := 7) (input := "+OO+OO+OO+OODOOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_30_28_64 : Covered .onePlane ⟨30, 28, 64⟩ :=
  covered_of_replay (n := 6) (input := "++DDDD+DDDD+DDDD+D+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_30_29_64 : Covered .onePlane ⟨30, 29, 64⟩ :=
  covered_of_replay (n := 6) (input :=
      "++D+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+\
       DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_31_28_64 : Covered .onePlane ⟨31, 28, 64⟩ :=
  covered_of_replay (n := 6) (input :=
      "++DDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDD\
       D".toList)
    (rest := []) (by decide +kernel)

private theorem box_31_29_64 : Covered .onePlane ⟨31, 29, 64⟩ :=
  covered_of_replay (n := 6) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+D\
       DD+DDDD+DDD+DDDD++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_30_30_64 : Covered .onePlane ⟨30, 30, 64⟩ :=
  covered_of_replay (n := 6) (input :=
      "+++DDDD+OODO+DDDD+DDDD+OO+OODOO++DDDD+DDDD+DDDD+DDDD++DDDD+OO+OODOO+D+DD\
       DD+DDDD+DDDD++DDDD+OODO+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_30_31_64 : Covered .onePlane ⟨30, 31, 64⟩ :=
  covered_of_replay (n := 6) (input := "+OO+OO+OO+OODOOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_62_60_128 : Covered .onePlane ⟨62, 60, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "++DDDD+D+DDDD+DDDD+DDDD+DDD+DDDD++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_62_61_128 : Covered .onePlane ⟨62, 61, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+D\
       DDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_63_60_128 : Covered .onePlane ⟨63, 60, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+D\
       DDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_63_61_128 : Covered .onePlane ⟨63, 61, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+D+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+\
       DDD+DDDD++D+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DD\
       DD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_62_62_128 : Covered .onePlane ⟨62, 62, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "+++DDDD+OODO+DDDD+DDDD+OO+OODOO++DDDD+DDDD+DDDD+D+DDDD+DDDD+DDDD++D+OODO\
       +DDDD+DDDD+OO+OODOO++DDDD+DDDD+DDDD+DDDD++DDDD+OODO+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_62_63_128 : Covered .onePlane ⟨62, 63, 128⟩ :=
  covered_of_replay (n := 5) (input := "+OO+OO+OO+OODOOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_126_124_256 : Covered .onePlane ⟨126, 124, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "++D+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+\
       DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_126_125_256 : Covered .onePlane ⟨126, 125, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+D\
       DDD+DDDD+D+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_127_124_256 : Covered .onePlane ⟨127, 124, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+D\
       DDD+DDDD+DDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_254_250_512 : Covered .onePlane ⟨254, 250, 512⟩ :=
  covered_of_replay (n := 3) (input := "++DDDD+DDDD+DDDD+DDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_254_251_512 : Covered .onePlane ⟨254, 251, 512⟩ :=
  covered_of_replay (n := 3) (input :=
      "++D+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDC++DDDD+DDDD+DDDD+DDDC++DDDC+CCCC+\
       CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_255_250_512 : Covered .onePlane ⟨255, 250, 512⟩ :=
  covered_of_replay (n := 3) (input :=
      "++DDD+DDDD++DDDD+DDDD+DDDD+DDDC++DDDD+DDDD+DDDD+DDDC++DDDC+CCCC+CCCC+CCC\
       C".toList)
    (rest := []) (by decide +kernel)

private theorem box_255_251_512 : Covered .onePlane ⟨255, 251, 512⟩ :=
  covered_of_replay (n := 3) (input :=
      "+++DDDC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCCCC\
       C".toList)
    (rest := []) (by decide +kernel)

private theorem box_252_252_512 : Covered .onePlane ⟨252, 252, 512⟩ :=
  covered_of_replay (n := 3) (input := "++DDDD+OODO+DDDD+D+OODO+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_252_253_512 : Covered .onePlane ⟨252, 253, 512⟩ :=
  covered_of_replay (n := 3) (input := "+OO+OO+OODOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_253_252_512 : Covered .onePlane ⟨253, 252, 512⟩ :=
  covered_of_replay (n := 3) (input :=
      "++D+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDC++DDDD+DDDD+DDDD+DDDC++DDDC+CCCC+\
       CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_253_253_512 : Covered .onePlane ⟨253, 253, 512⟩ :=
  covered_of_replay (n := 3) (input :=
      "+++DDDC+OOCO+CCCC+CCCC+OO+OOCOO++CCCC+CCCC+CCCC+CCCC++CCCCCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_126_127_256 : Covered .onePlane ⟨126, 127, 256⟩ :=
  covered_of_replay (n := 4) (input := "+OO+OO+OOCOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_127_126_256 : Covered .onePlane ⟨127, 126, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "++++DDDC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCCC\
       CC+++CCCCCCC+CCCC+CCCC+CCCC+++CCCCCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCC\
       C".toList)
    (rest := []) (by decide +kernel)

private theorem box_127_127_256 : Covered .onePlane ⟨127, 127, 256⟩ :=
  covered_of_replay (n := 4) (input := "+++CCCC+OOCO+CCCC+CCCC+OOCO++CCCCCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_0_1_2 : Covered .onePlane ⟨0, 1, 2⟩ :=
  covered_of_replay (n := 11) (input := "+OO+OO+OO+OO+OO+OO+OO+OO+OOCOOOOOOOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_2_0_4 : Covered .onePlane ⟨2, 0, 4⟩ :=
  covered_of_replay (n := 10) (input :=
      "+++AA+AAAAĵ+ĵĵĵĵ++AAAAĵ+AAAAĵ+ĵĵĵĵ++ĵĵĵĵ+ĵĴĵĵ+ĵĵĵĵ+ĵĵĵ+AAAA+++AAAAĵ+AAAA\
       ĵ+ĵĵĵĵ++AAAAĵOO+ĵĵOO++ĵĵĵĵ++AAAA+AĵAĵ+AAAA+ĵĵĵĵ+ĵĵOO++AĵOO+ĵOOOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_8_4_16 : Covered .onePlane ⟨8, 4, 16⟩ :=
  covered_of_replay (n := 8) (input := "++AĳAA+ĳĲĳĲ+AAAA+Aĳĳĳ".toList)
    (rest := []) (by decide +kernel)

private theorem box_8_5_16 : Covered .onePlane ⟨8, 5, 16⟩ :=
  covered_of_replay (n := 8) (input :=
      "+++DDDD+DDDDĲ+DDDD++DDDD+DDDD+DDDD+Dİ+DDDDİ+Ĳ+DDDDĳĲ++DDDı+ıİıİ+DĲĲĲ+ııı\
       ı".toList)
    (rest := []) (by decide +kernel)

private theorem box_9_4_16 : Covered .onePlane ⟨9, 4, 16⟩ :=
  covered_of_replay (n := 8) (input := "++AĵAĵ+ĵĳĵĵ+ĵĵĵĵ+ĵĵĵĵ".toList)
    (rest := []) (by decide +kernel)

private theorem box_9_5_16 : Covered .onePlane ⟨9, 5, 16⟩ :=
  covered_of_replay (n := 8) (input :=
      "++ĳ+DDDĳĳ+AĳAA++ĳĲĳĲ+ĲıĲĲ+ĳĳĳĳ+ĲĲĳĲ+ĵ+AAAAĵ+AAAA++AĳAA+ĳĳĳĳ+AAAA+AĳAĳ".toList)
    (rest := []) (by decide +kernel)

private theorem box_16_12_32 : Covered .onePlane ⟨16, 12, 32⟩ :=
  covered_of_replay (n := 7) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDDİ+DDDD++DDDD+DDDD+\
       DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_32_26_64 : Covered .onePlane ⟨32, 26, 64⟩ :=
  covered_of_replay (n := 6) (input := "++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_32_27_64 : Covered .onePlane ⟨32, 27, 64⟩ :=
  covered_of_replay (n := 6) (input :=
      "++DDDD+D+DDDD+DDDD+DDDD+D+DDDDD+DDDD++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_33_26_64 : Covered .onePlane ⟨33, 26, 64⟩ :=
  covered_of_replay (n := 6) (input := "++DDDD+DDD+DDDD+DDDD+D+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_33_27_64 : Covered .onePlane ⟨33, 27, 64⟩ :=
  covered_of_replay (n := 6) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+D\
       DDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_17_12_32 : Covered .onePlane ⟨17, 12, 32⟩ :=
  covered_of_replay (n := 7) (input :=
      "++İ+DDDDİİ++DDDD+DDDD+DDDD+DDDD+İİİİ++DDDD+DDDį+DDDD+DİDİ".toList)
    (rest := []) (by decide +kernel)

private theorem box_34_26_64 : Covered .onePlane ⟨34, 26, 64⟩ :=
  covered_of_replay (n := 6) (input :=
      "++DDDį++DDDD+DDDD+DDDD+DDDD+Dįįį++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_34_27_64 : Covered .onePlane ⟨34, 27, 64⟩ :=
  covered_of_replay (n := 6) (input :=
      "+++DDDDĮ+DDDDĮ++DDDD+DDDD+DDDD+DDDD++DDDDĮ+DDDD+DDDD++DDDD+D+DDDDDĮ+DDDĮ\
       +ĮĮĮĮ".toList)
    (rest := []) (by decide +kernel)

private theorem box_35_26_64 : Covered .onePlane ⟨35, 26, 64⟩ :=
  covered_of_replay (n := 6) (input := "++įįįį+į+DDDDį+DDDD+įįįį+įįįį".toList)
    (rest := []) (by decide +kernel)

private theorem box_35_27_64 : Covered .onePlane ⟨35, 27, 64⟩ :=
  covered_of_replay (n := 6) (input :=
      "+++DDDD+DDDD+DDDD+DDDĮ++DĮĮĮ+ĮĮĮĮ+ĮĮĮĮ+ĮĮĮĮ++DDDD+DĮDĮ+DDDD+įĮįĮ++ĮĮĮĮ+Į\
       ĮĮĮ+ĮĮĮĮ+ĮĮĮ+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_32_28_64 : Covered .onePlane ⟨32, 28, 64⟩ :=
  covered_of_replay (n := 6) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+D\
       DDD+DDDD+DDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_64_58_128 : Covered .onePlane ⟨64, 58, 128⟩ :=
  covered_of_replay (n := 5) (input := "++DDDD+DDDD+DDDD+D+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_64_59_128 : Covered .onePlane ⟨64, 59, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+D\
       DDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_65_58_128 : Covered .onePlane ⟨65, 58, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "++D+DDDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD\
       +DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_65_59_128 : Covered .onePlane ⟨65, 59, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+D\
       DD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_66_56_128 : Covered .onePlane ⟨66, 56, 128⟩ :=
  covered_of_replay (n := 5) (input := "++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_66_57_128 : Covered .onePlane ⟨66, 57, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "++DDDD++DDDD+DDDD+DDDD+DDDD+D+DDDDĭ+DDDD++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_67_56_128 : Covered .onePlane ⟨67, 56, 128⟩ :=
  covered_of_replay (n := 5) (input := "++DDDD+DDD+DDDD+DDDD+D+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_67_57_128 : Covered .onePlane ⟨67, 57, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "++ĭĭĭĭ++DDDD+DDDD+DDDD+DDDD+ĭĭĭĭ++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_66_58_128 : Covered .onePlane ⟨66, 58, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+D\
       DDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_132_118_256 : Covered .onePlane ⟨132, 118, 256⟩ :=
  covered_of_replay (n := 4) (input := "++DDDD+DDDD+DDDD+D+DDDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_132_119_256 : Covered .onePlane ⟨132, 119, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "++DĬ+DDDDĬ++DDDD+DDDD+DDDD+DDDD++DDDDĬ+DDDDĬ++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_133_118_256 : Covered .onePlane ⟨133, 118, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "++DDD+DDDD++DDDD+DDDD+DDDD+DDDD+D+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_133_119_256 : Covered .onePlane ⟨133, 119, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "+++DDDDĬ+DDDDĬ+Ĭ+DDDDĬ+DDDD++DDDDĬ+DDDDĬ+Ĭ+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_134_116_256 : Covered .onePlane ⟨134, 116, 256⟩ :=
  covered_of_replay (n := 4) (input := "++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_134_117_256 : Covered .onePlane ⟨134, 117, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "++DDDD+D+DDDD+DDDD+DDDD+DDD+DDDD++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_135_116_256 : Covered .onePlane ⟨135, 116, 256⟩ :=
  covered_of_replay (n := 4) (input := "++DDDD+DDDD+DDDD+D+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_135_117_256 : Covered .onePlane ⟨135, 117, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+D\
       DDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_134_118_256 : Covered .onePlane ⟨134, 118, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+D\
       DDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_134_119_256 : Covered .onePlane ⟨134, 119, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DĬĬC+DĬDĬ+ĬCCC++DDDD+DDDĬ+DDDD+DCCC++ĬCCC+C\
       CCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_135_118_256 : Covered .onePlane ⟨135, 118, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDC++DDDD+DDDD+DDDD+DDDC++DDDC+C\
       CCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_135_119_256 : Covered .onePlane ⟨135, 119, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "+++DCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCCCC\
       C".toList)
    (rest := []) (by decide +kernel)

private theorem box_64_60_128 : Covered .onePlane ⟨64, 60, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDD+DDDD++DDDD+DDDD+DDDD+DDDD++DD\
       DD++DDDD+DDDD+DDDD+DDDD+D+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_128_122_256 : Covered .onePlane ⟨128, 122, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "++DDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDD\
       D".toList)
    (rest := []) (by decide +kernel)

private theorem box_128_123_256 : Covered .onePlane ⟨128, 123, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+D\
       DDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_129_122_256 : Covered .onePlane ⟨129, 122, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+D\
       DDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_258_246_512 : Covered .onePlane ⟨258, 246, 512⟩ :=
  covered_of_replay (n := 3) (input := "++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_258_247_512 : Covered .onePlane ⟨258, 247, 512⟩ :=
  covered_of_replay (n := 3) (input :=
      "++DDDD+D+DDDD+DDDD+DDDD+D+DDDD+DDDD+DDDD++DDDD+DCCC+DCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_259_246_512 : Covered .onePlane ⟨259, 246, 512⟩ :=
  covered_of_replay (n := 3) (input :=
      "++DDDD+D+DDDD+DDDD+DDDD+D+DDDDD+DDDD++DDDD+DCCC+DCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_259_247_512 : Covered .onePlane ⟨259, 247, 512⟩ :=
  covered_of_replay (n := 3) (input :=
      "+++DDDD+DCCC+DCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+C\
       CCC+CCCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_130_120_256 : Covered .onePlane ⟨130, 120, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "++DDDD+D+DDDD+DDDD+DDDD+D+DDDDD+DDDD++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_130_121_256 : Covered .onePlane ⟨130, 121, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+D\
       DDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_131_120_256 : Covered .onePlane ⟨131, 120, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+D\
       DDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_131_121_256 : Covered .onePlane ⟨131, 121, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDD+DCCC++DDDD+DDDD+DDDD+DDDD++DD\
       D+DCCC++DCCC+CCCC+CCCC+CCCC++DCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_260_244_512 : Covered .onePlane ⟨260, 244, 512⟩ :=
  covered_of_replay (n := 3) (input := "++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_260_245_512 : Covered .onePlane ⟨260, 245, 512⟩ :=
  covered_of_replay (n := 3) (input := "++DDDD+DDD+DDDD+DDD+DDDD++DDDD+DCCC+DDDC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_261_244_512 : Covered .onePlane ⟨261, 244, 512⟩ :=
  covered_of_replay (n := 3) (input := "++DDDD+DDDD+DDDD+D+DDDC+DDDC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_261_245_512 : Covered .onePlane ⟨261, 245, 512⟩ :=
  covered_of_replay (n := 3) (input :=
      "+++DDDD+DDDC+DDDC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+C\
       CCC+CCCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_130_123_256 : Covered .onePlane ⟨130, 123, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "++++DDDD+DCCC+DCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+\
       CCCC+CCCCC+++CCCC+CCCC+CCCCC+CCCC+CCCC+CCCC+++CCCC+CCCC+CCCCC+CCCC+CCCC+\
       CCCC++CCCC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_131_122_256 : Covered .onePlane ⟨131, 122, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "+++D+DDDC+DDDC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC\
       +CCCCC+++CCCC+CCCC+CCCCC+CCCC+CCCC+CCCC+++CCCC+CCCC+CCCCC+CCCC++CCCCCCC+\
       CCCC++CCCC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_131_123_256 : Covered .onePlane ⟨131, 123, 256⟩ :=
  covered_of_replay (n := 4) (input := "+++CCCC+CCCC+CCCC+CCCC++CCCCCCC++CCCCC+CCCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_256_248_512 : Covered .onePlane ⟨256, 248, 512⟩ :=
  covered_of_replay (n := 3) (input := "++DDDD+DDDD+DDDD+DDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_256_249_512 : Covered .onePlane ⟨256, 249, 512⟩ :=
  covered_of_replay (n := 3) (input :=
      "++DDD+DDDD++DDDD+DDDD+DDDD+DDDC++DDDD+DDDD+DDDD+DDDC++DDDC+CCCC+CCCC+CCC\
       C".toList)
    (rest := []) (by decide +kernel)

private theorem box_257_248_512 : Covered .onePlane ⟨257, 248, 512⟩ :=
  covered_of_replay (n := 3) (input :=
      "++DDD+DDDD++DDDD+DDDD+DDDD+DDDC++DDDD+DDDD+DDDD+DDDC++DDDC+CCCC+CCCC+CCC\
       C".toList)
    (rest := []) (by decide +kernel)

private theorem box_257_249_512 : Covered .onePlane ⟨257, 249, 512⟩ :=
  covered_of_replay (n := 3) (input :=
      "+++DDDC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCCCC\
       C".toList)
    (rest := []) (by decide +kernel)

private theorem box_128_125_256 : Covered .onePlane ⟨128, 125, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "++++DDDC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCCC\
       CC+++CCCCCCC+CCCC+CCCC+CCCC+++CCCCCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCC\
       C".toList)
    (rest := []) (by decide +kernel)

private theorem box_129_124_256 : Covered .onePlane ⟨129, 124, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "++++DDDC+CCCC+DCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCCC\
       CC+++CCCCCCC+CCCC+CCCC+CCCC+++CCCCC+CCCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC\
       +CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_129_125_256 : Covered .onePlane ⟨129, 125, 256⟩ :=
  covered_of_replay (n := 4) (input := "+++CCCC+CCCC+CCCC+CCCC++CCCCCCC++CCCCCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_64_63_128 : Covered .onePlane ⟨64, 63, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "++++CCCC+CCCC+CCCC+CCCC++CCCCCCC++CCCCCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCC\
       C+CCCC+CCCC+CCCC++CCCC+CCCC+CCCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_65_62_128 : Covered .onePlane ⟨65, 62, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "++++CCCC+CCCC+CCCC+CCCC++CCCCCCC++CCCCCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCC\
       C+CCCC+CCCC+CCCC++CCCC+CCCC+CCCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_65_63_128 : Covered .onePlane ⟨65, 63, 128⟩ :=
  covered_of_replay (n := 5) (input := "+++CCCC+CCCC+CCCCC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_132_120_256 : Covered .onePlane ⟨132, 120, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+D\
       DD+CCCC+DDD+CCCC++CCCC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_264_242_512 : Covered .onePlane ⟨264, 242, 512⟩ :=
  covered_of_replay (n := 3) (input :=
      "++DDDD+D+CCCC+CCCC+CCCC+D+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_264_243_512 : Covered .onePlane ⟨264, 243, 512⟩ :=
  covered_of_replay (n := 3) (input := "+++CCCC+CCCC+CCCC+CCCC++CCCCCCC++CCCCCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_265_242_512 : Covered .onePlane ⟨265, 242, 512⟩ :=
  covered_of_replay (n := 3) (input := "+++CCCC+CCCC+CCCC+CCCC++CCCCCCC++CCCCCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_265_243_512 : Covered .onePlane ⟨265, 243, 512⟩ :=
  covered_of_replay (n := 3) (input := "++CCCC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_133_120_256 : Covered .onePlane ⟨133, 120, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "+++DDDD+DDDD+DDDD+D+CCCC+CCCC+CCCC++D+CCCC+CCCC+CCCC++CCCCC+CCCCC++CCCC+\
       CCCC+CCCCC+CCCC++DDD+CCCC++CCCC+CCCC+CCCCC+Ĭ+CCCCĬC+CCCC++CCCC+CCCC+CCCC\
       +CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_133_121_256 : Covered .onePlane ⟨133, 121, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "+++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCCC++CCCC+CCCC+CCCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_66_61_128 : Covered .onePlane ⟨66, 61, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "++++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCCC++CCCC+CCCC+CCCCC+CCCC++CCCC+CCC\
       C+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_67_60_128 : Covered .onePlane ⟨67, 60, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "++++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCCC\
       CC++CCCC+CCCC+CCCC+CCCC+++CCCCCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_67_61_128 : Covered .onePlane ⟨67, 61, 128⟩ :=
  covered_of_replay (n := 5) (input := "+++CCCC+CCCC+CCCC+CCCC++CCCCCCC++CCCCCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_33_31_64 : Covered .onePlane ⟨33, 31, 64⟩ :=
  covered_of_replay (n := 6) (input :=
      "++++CCCC+CCCC+CCCC+CCCC+CCCC++CCCCCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CC\
       CC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_68_56_128 : Covered .onePlane ⟨68, 56, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "++D+DDDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD\
       +DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_68_57_128 : Covered .onePlane ⟨68, 57, 128⟩ :=
  covered_of_replay (n := 5) (input := "++ĭĭĭĭ+ĭ+DDDDĭ+DDDD+ĭĭĭ+DDDD++DDDD+DĭDĭ+DDDD+ĭĭĭĭ".toList)
    (rest := []) (by decide +kernel)

private theorem box_69_56_128 : Covered .onePlane ⟨69, 56, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+D\
       DDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_69_57_128 : Covered .onePlane ⟨69, 57, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "++ĭ+DDDD+DDDD+DDDĭ++Dĭĭĭ+ĭĭĭĭ+ĭĭĭĭ+ĭĭĭĭ++DDDD+Dĭĭĭ+DDDĭ+ĭĭĭĭ++ĭĭĭĭ+ĭĭĭĭ+\
       ĭĭĭĭ+ĭĭĭ+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_136_116_256 : Covered .onePlane ⟨136, 116, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "++DDD+DDDD++DDDD+DDDD+DDDD+DDDD+D+DDDDĭ+DDDD++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_136_117_256 : Covered .onePlane ⟨136, 117, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+D\
       CCC+DCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_137_116_256 : Covered .onePlane ⟨137, 116, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "++ĭ+DDDDĭ+DDDD++DDDD+DDDD+DDDD+DDDD+ĭĭĭĭ++DDDD+DDDC+DDDD+DCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_137_117_256 : Covered .onePlane ⟨137, 117, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "+++DDDD+DDDC+DDDC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+C\
       CCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_68_59_128 : Covered .onePlane ⟨68, 59, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "++++DDDD+CCCC+DCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+\
       CCCC+CCCCC+++CCCCC+CCCCC+CCCC+CCCC+CCCC+++CCCC+CCCC+CCCCC+CCCC+CCCC+CCCC\
       ++CCCC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_138_116_256 : Covered .onePlane ⟨138, 116, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "++ĭĭĭĭ++DCCC+CCCC+CCCC+CCCC+ĭĭĭĭ++CCCC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_138_117_256 : Covered .onePlane ⟨138, 117, 256⟩ :=
  covered_of_replay (n := 4) (input := "+++CCCC+CCCC+CCCC+CCCC++CCCCCCC++CCCCCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_139_116_256 : Covered .onePlane ⟨139, 116, 256⟩ :=
  covered_of_replay (n := 4) (input :=
      "++ĭ+CCCCĭ+CCCC++CCCC+CCCC+CCCCC++CCCC+CCCC+CCCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_139_117_256 : Covered .onePlane ⟨139, 117, 256⟩ :=
  covered_of_replay (n := 4) (input := "++CCCC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_69_59_128 : Covered .onePlane ⟨69, 59, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "+++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCCC++CCCC+CCCC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_70_56_128 : Covered .onePlane ⟨70, 56, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "++Į+DDDDĮ+DDDD++DDDD+DDDD+DDDD+DDD+DDDD+Į+DDDDĮĮ++DDDD+D+DDDD+DDDD+DDDD+\
       DDDĮ++DDDD+DCCCĮ+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_70_57_128 : Covered .onePlane ⟨70, 57, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "+++Dĭĭĭ+ĭĭĭĭ+ĭĭĭĭ+ĭĭĭĭ++ĭĭĭĭ+ĭ+CCCC+CCCC+CCCC+ĭ+CCCCĭ+CCCC++CCCCCCC++ĭĭĭ\
       ĭ+ĭĭĭĭ+ĭĭĭĭ+ĭ+CCCC+CCCCC+++CCCCC+CCCCC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_71_56_128 : Covered .onePlane ⟨71, 56, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "++Į+DDDD+DDDD+DDDĮ++DĮĮĮ+Į+CCCCĮ+CCCC+ĮĮĮĮ+ĮĮĮĮ++DDDD+DĮĮĮ+DDDĮ+ĮĮĮĮ++ĮĮ\
       ĮĮ+ĮCĮC+ĮĮĮC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_71_57_128 : Covered .onePlane ⟨71, 57, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "+++ĭĭĭ+CCCC+CCCC+ĭCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CC\
       CC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_35_29_64 : Covered .onePlane ⟨35, 29, 64⟩ :=
  covered_of_replay (n := 6) (input :=
      "++++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCCC\
       +CCCCC+++CCCCCCC+CCCC+CCCC+CCCC+++CCCC+CCCC+CCCCC+CCCC+CCCC+CCCC++CCCC+C\
       CCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_34_30_64 : Covered .onePlane ⟨34, 30, 64⟩ :=
  covered_of_replay (n := 6) (input :=
      "++++CCCC+CCCC+CCCC+CCCC++CCCCCCC++CCCC+CCCC+CCCCC+CCCC++CCCC+CCCC+CCCC+C\
       CCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_34_31_64 : Covered .onePlane ⟨34, 31, 64⟩ :=
  covered_of_replay (n := 6) (input :=
      "+++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCCC++CCCC+CCCC+CCCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_35_30_64 : Covered .onePlane ⟨35, 30, 64⟩ :=
  covered_of_replay (n := 6) (input :=
      "+++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCCCC\
       C".toList)
    (rest := []) (by decide +kernel)

private theorem box_35_31_64 : Covered .onePlane ⟨35, 31, 64⟩ :=
  covered_of_replay (n := 6) (input := "++CCCC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_18_12_32 : Covered .onePlane ⟨18, 12, 32⟩ :=
  covered_of_replay (n := 7) (input :=
      "++ıİıı++DDDD+İİİİ+DıDı+İİİİ+ı+DDDDĲ+DĲDĲ++ıııı+ıİıİ+ııĲı+ıııı".toList)
    (rest := []) (by decide +kernel)

private theorem box_36_26_64 : Covered .onePlane ⟨36, 26, 64⟩ :=
  covered_of_replay (n := 6) (input := "++İįİį+į+DDDDį+DDDD+İİİİ++DDDD+DDDį+DDDD+DįDį".toList)
    (rest := []) (by decide +kernel)

private theorem box_36_27_64 : Covered .onePlane ⟨36, 27, 64⟩ :=
  covered_of_replay (n := 6) (input :=
      "+++DįDį+įįįį+įįįį+įįįį++ĮĮĮĮ+Į+DDDD+DDDD+DDDD+įĮį+DDDD++DDDD+DĮDĮ+DDDD+Į\
       ĮĮĮ++įįįį+įįįį+įįįį+įįįį++įįįį++DįDį+ĮCCC+DįįC+CCCC+į+Dįįįį+įCįC++CCCC+C\
       CCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_37_26_64 : Covered .onePlane ⟨37, 26, 64⟩ :=
  covered_of_replay (n := 6) (input :=
      "++İİİİ++DDDD+İİİİ+DİDİ+İİİİ+İ+DDDDı+DDDD++DİDİ+İİİİ+İİıİ+İİİİ".toList)
    (rest := []) (by decide +kernel)

private theorem box_74_54_128 : Covered .onePlane ⟨74, 54, 128⟩ :=
  covered_of_replay (n := 5) (input := "++įįİį+įįįį+İįİİ+į+įįįC+İİİİ+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_74_55_128 : Covered .onePlane ⟨74, 55, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "+++įįįC+CCCC+įCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+C\
       CCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_75_54_128 : Covered .onePlane ⟨75, 54, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "++İİİİ++İCİC+CCCC+CCCC+CCCC+İ+İCCC+İİİC+CCCC++CCCC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_75_55_128 : Covered .onePlane ⟨75, 55, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "+++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCCC++CCCC+CCCC+CCCC+CCCC++CCCCCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_19_12_32 : Covered .onePlane ⟨19, 12, 32⟩ :=
  covered_of_replay (n := 7) (input :=
      "++Ĳ+DĲĳĲĲ+ĳĲĳĳ++ĲĲĲĲ+ıııı+ĲĲĲĲ+ĲıĲĲ+ĳ+ĳĳĳĳ+AĳAA+ĳĳĳĳ++ĳĲĳĳ+ĲĲĲĲ+ĳĳĳĳ+ĳĲĳ\
       ĳ".toList)
    (rest := []) (by decide +kernel)

private theorem box_38_26_64 : Covered .onePlane ⟨38, 26, 64⟩ :=
  covered_of_replay (n := 6) (input :=
      "++ı+DDDıı+DıDı++ıİıı+İ+İİİİİ+ı+CCCCıC+ıııı+ı+ıCıCı+CCCC+ı+ııııı+ııĲı++ıı\
       ıı++ıCıC+CCCC+CCCC+CCCC+ı+ıCıC+ĲıĲĲ++CCCCCCC++CCCC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_76_54_128 : Covered .onePlane ⟨76, 54, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "+++İCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+C\
       CCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_76_55_128 : Covered .onePlane ⟨76, 55, 128⟩ :=
  covered_of_replay (n := 5) (input := "+++CCCC+CCCC+CCCCC+CCCC++CCCCC+CCCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_77_54_128 : Covered .onePlane ⟨77, 54, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "+++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCCC+\
       CCCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_77_55_128 : Covered .onePlane ⟨77, 55, 128⟩ :=
  covered_of_replay (n := 5) (input := "++CCCC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_78_52_128 : Covered .onePlane ⟨78, 52, 128⟩ :=
  covered_of_replay (n := 5) (input := "+Ĳ+ĲĲĲĲĲ+ĲĲĲ+ĲĲĲC".toList)
    (rest := []) (by decide +kernel)

private theorem box_78_53_128 : Covered .onePlane ⟨78, 53, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "+++ĲĲĲC+CCCCĲ+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+\
       CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_79_52_128 : Covered .onePlane ⟨79, 52, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "++ĲĲĳĲ+Ĳ+ĲC+CCCCC+ĳĲĳĳ++CCCCCCC+ĳĳĳĳ++ĳĳĳĳ+CCCCĳ+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_79_53_128 : Covered .onePlane ⟨79, 53, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "+++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+C\
       CCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_39_27_64 : Covered .onePlane ⟨39, 27, 64⟩ :=
  covered_of_replay (n := 6) (input :=
      "++++CCCC+CCCC+CCCC+CCCC++CCCCC+CCCCC++CCCC+CCCC+CCCC+CCCC+CCCC++CCCC+CCC\
       C+CCCC+CCCC+++CCCC+CCCC+CCCCC+CCCC++CCCCC+CCCCC+CCCC++CCCC+CCCC+CCCC+CCC\
       C".toList)
    (rest := []) (by decide +kernel)

private theorem box_72_56_128 : Covered .onePlane ⟨72, 56, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "+++DĮĮĮ+ĮĮĮĮ+ĮĮĮĮ+ĮCCC++CCCC+CCCC+CCCC+CCCC++ĮĮĮC+CCCC+CCCC+CCCC++CCCC+C\
       CCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_72_57_128 : Covered .onePlane ⟨72, 57, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "+++CCCC+CCCC+CCCC+CCCC++CCCCCCC++CCCC+CCCC+CCCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_73_56_128 : Covered .onePlane ⟨73, 56, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "+++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCCC+\
       CCCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_73_57_128 : Covered .onePlane ⟨73, 57, 128⟩ :=
  covered_of_replay (n := 5) (input := "++CCCC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_36_29_64 : Covered .onePlane ⟨36, 29, 64⟩ :=
  covered_of_replay (n := 6) (input :=
      "+++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+C\
       CCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_37_28_64 : Covered .onePlane ⟨37, 28, 64⟩ :=
  covered_of_replay (n := 6) (input :=
      "++++CCCC+CCCC+CCCCC+CCCC++CCCCCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+C\
       CCC+CCCC++CCCC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_37_29_64 : Covered .onePlane ⟨37, 29, 64⟩ :=
  covered_of_replay (n := 6) (input :=
      "+++CCCC+CCCC+CCCC+CCCC++CCCCC+CCCCC++CCCC+CCCC+CCCC+CCCC++CCCCCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_18_15_32 : Covered .onePlane ⟨18, 15, 32⟩ :=
  covered_of_replay (n := 7) (input :=
      "++++CCCC+CCCC+CCCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+\
       CCCC++CCCC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_38_28_64 : Covered .onePlane ⟨38, 28, 64⟩ :=
  covered_of_replay (n := 6) (input :=
      "+++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+C\
       CCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_38_29_64 : Covered .onePlane ⟨38, 29, 64⟩ :=
  covered_of_replay (n := 6) (input := "+++CCCC+CCCC+CCCC+CCCC+CCCC++CCCCC+CCCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_39_28_64 : Covered .onePlane ⟨39, 28, 64⟩ :=
  covered_of_replay (n := 6) (input :=
      "+++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+C\
       CCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_39_29_64 : Covered .onePlane ⟨39, 29, 64⟩ :=
  covered_of_replay (n := 6) (input := "+++CCCCC+CCCCC+CCCC++CCCCC+CCCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_19_15_32 : Covered .onePlane ⟨19, 15, 32⟩ :=
  covered_of_replay (n := 7) (input :=
      "+++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCO++CCCC+C\
       CCC+COOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_5_2_8 : Covered .onePlane ⟨5, 2, 8⟩ :=
  covered_of_replay (n := 9) (input :=
      "+++ĵĵĵĵ+ĵĵĵĵ+ĵĵĵĵ+ĵĵĵĵ++ĵ+AAAA+AAAA+AAAA++AAAA+ĵĵĵĵ+AAAA+ĵĵĵĵ++AAAA+AAAA\
       OO++AĵOO+ĵĵOOOOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_20_12_32 : Covered .onePlane ⟨20, 12, 32⟩ :=
  covered_of_replay (n := 7) (input :=
      "++Ĵ+AĳAAĵ+AAAA++ĳĳAĳ+ĳĳĳ+ĳĳĳĳ+AAAA+ĳ+ĳĴĴĴAĴ+ĵ+AAAAĵ+AAAO++AAAA+AAAA+AAOO\
       +AOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_80_52_128 : Covered .onePlane ⟨80, 52, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "++ĳĳĳĳ++ĳCĳC+CCCC+ĳCCC+CCCC+ĳ+ĳĳĳ+CCCC+ĳĳĳĴ+Ĵ+CCCCĴĴ++CCCC+CCCC+CCCC+CCC\
       C".toList)
    (rest := []) (by decide +kernel)

private theorem box_80_53_128 : Covered .onePlane ⟨80, 53, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "+++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+C\
       CCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_81_52_128 : Covered .onePlane ⟨81, 52, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "++Ĵ+ĴĴĴCĴĴ++CCCC+CCCC+CCCC+CCCC+Ĵ+ĴCĴC+AĴAA+ĴC+CCCCC++CCCC+CCCC+CCCC+CCC\
       C".toList)
    (rest := []) (by decide +kernel)

private theorem box_81_53_128 : Covered .onePlane ⟨81, 53, 128⟩ :=
  covered_of_replay (n := 5) (input :=
      "+++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+C\
       CCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_40_27_64 : Covered .onePlane ⟨40, 27, 64⟩ :=
  covered_of_replay (n := 6) (input :=
      "++++CCCCC+CCCCC+CCCC++CCCCC+CCCCC+CCCC++CCCC+CCCC+CCCC+CCCC+++CCCCC+CCCC\
       C+CCCC++CCCCC+CCCCC+CCCC++CCCC+CCCC+CCOO+COOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_41_26_64 : Covered .onePlane ⟨41, 26, 64⟩ :=
  covered_of_replay (n := 6) (input :=
      "+++A+ACACAA++CCCC+CCCCA+CCCCA+AOOO+++CCCC+CCCC+CCCO+CCOO++CCCC+CCCOOOOOO\
       O".toList)
    (rest := []) (by decide +kernel)

private theorem box_41_27_64 : Covered .onePlane ⟨41, 27, 64⟩ :=
  covered_of_replay (n := 6) (input := "++++CCOOOOOOOOOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_21_12_32 : Covered .onePlane ⟨21, 12, 32⟩ :=
  covered_of_replay (n := 7) (input := "O".toList)
    (rest := []) (by decide +kernel)

private theorem box_21_13_32 : Covered .onePlane ⟨21, 13, 32⟩ :=
  covered_of_replay (n := 7) (input := "O".toList)
    (rest := []) (by decide +kernel)

private theorem box_10_7_16 : Covered .onePlane ⟨10, 7, 16⟩ :=
  covered_of_replay (n := 8) (input :=
      "+++++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCOOOO++COOOOOO+++CC\
       CC+CCCC+CCOO+COOO+CCOOOOOOOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_11_6_16 : Covered .onePlane ⟨11, 6, 16⟩ :=
  covered_of_replay (n := 8) (input := "O".toList)
    (rest := []) (by decide +kernel)

private theorem box_11_7_16 : Covered .onePlane ⟨11, 7, 16⟩ :=
  covered_of_replay (n := 8) (input := "O".toList)
    (rest := []) (by decide +kernel)

private theorem box_3_0_4 : Covered .onePlane ⟨3, 0, 4⟩ :=
  covered_of_replay (n := 10) (input := "O".toList)
    (rest := []) (by decide +kernel)

private theorem box_3_1_4 : Covered .onePlane ⟨3, 1, 4⟩ :=
  covered_of_replay (n := 10) (input := "O".toList)
    (rest := []) (by decide +kernel)

private theorem box_16_16_32 : Covered .onePlane ⟨16, 16, 32⟩ :=
  covered_of_replay (n := 7) (input :=
      "+++++CCCC+OOCO+CCCCC+OOCO+CCCC+CCCC+OO+OOCOO++CCCC+CCCC+CCCC+CCCC++CCCC+\
       OOCO+CCCC+CCCC+OO+OOCOO+++CCCC+CCCC+CCCC+CCCC++CCCCCCC++CCCCCCC+CCCC++CC\
       CC+OOCO+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_16_17_32 : Covered .onePlane ⟨16, 17, 32⟩ :=
  covered_of_replay (n := 7) (input := "+OO+OO+OOCOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_17_16_32 : Covered .onePlane ⟨17, 16, 32⟩ :=
  covered_of_replay (n := 7) (input :=
      "+++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+C\
       CCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_17_17_32 : Covered .onePlane ⟨17, 17, 32⟩ :=
  covered_of_replay (n := 7) (input :=
      "+++CCCC+OOCO+CCCC+CCCC+OO+OOCOO++CCCC+CCCC+CCCC+CCCC++CCCC+OOCO+CCCC+CCC\
       C".toList)
    (rest := []) (by decide +kernel)

private theorem box_8_9_16 : Covered .onePlane ⟨8, 9, 16⟩ :=
  covered_of_replay (n := 8) (input := "+OO+OO+OO+OOCOOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_18_16_32 : Covered .onePlane ⟨18, 16, 32⟩ :=
  covered_of_replay (n := 7) (input :=
      "+++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+C\
       CCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_18_17_32 : Covered .onePlane ⟨18, 17, 32⟩ :=
  covered_of_replay (n := 7) (input :=
      "+++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC++CCCC+C\
       CCC+CCCC+CCOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_19_16_32 : Covered .onePlane ⟨19, 16, 32⟩ :=
  covered_of_replay (n := 7) (input :=
      "+++CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCO+COOO++CCOOOOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_19_17_32 : Covered .onePlane ⟨19, 17, 32⟩ :=
  covered_of_replay (n := 7) (input := "+++CCCO+CCOOOOOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_9_9_16 : Covered .onePlane ⟨9, 9, 16⟩ :=
  covered_of_replay (n := 8) (input :=
      "++++CCCC+OOCO+CCCC+CCCC+OO+OOCOO++CCCC+CCOOOOO+OOOOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_4_5_8 : Covered .onePlane ⟨4, 5, 8⟩ :=
  covered_of_replay (n := 9) (input := "+OOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_5_4_8 : Covered .onePlane ⟨5, 4, 8⟩ :=
  covered_of_replay (n := 9) (input := "O".toList)
    (rest := []) (by decide +kernel)

private theorem box_5_5_8 : Covered .onePlane ⟨5, 5, 8⟩ :=
  covered_of_replay (n := 9) (input := "O".toList)
    (rest := []) (by decide +kernel)

private theorem box_2_3_4 : Covered .onePlane ⟨2, 3, 4⟩ :=
  covered_of_replay (n := 10) (input := "O".toList)
    (rest := []) (by decide +kernel)

private theorem box_3_2_4 : Covered .onePlane ⟨3, 2, 4⟩ :=
  covered_of_replay (n := 10) (input := "O".toList)
    (rest := []) (by decide +kernel)

private theorem box_3_3_4 : Covered .onePlane ⟨3, 3, 4⟩ :=
  covered_of_replay (n := 10) (input := "O".toList)
    (rest := []) (by decide +kernel)

private theorem box_3_2_8 : Covered .onePlane ⟨3, 2, 8⟩ :=
  .split box_6_4_16 box_6_5_16 box_7_4_16 box_7_5_16

private theorem box_7_6_16 : Covered .onePlane ⟨7, 6, 16⟩ :=
  .split box_14_12_32 box_14_13_32 box_15_12_32 box_15_13_32

private theorem box_15_14_32 : Covered .onePlane ⟨15, 14, 32⟩ :=
  .split box_30_28_64 box_30_29_64 box_31_28_64 box_31_29_64

private theorem box_31_30_64 : Covered .onePlane ⟨31, 30, 64⟩ :=
  .split box_62_60_128 box_62_61_128 box_63_60_128 box_63_61_128

private theorem box_127_125_256 : Covered .onePlane ⟨127, 125, 256⟩ :=
  .split box_254_250_512 box_254_251_512 box_255_250_512 box_255_251_512

private theorem box_63_62_128 : Covered .onePlane ⟨63, 62, 128⟩ :=
  .split box_126_124_256 box_126_125_256 box_127_124_256 box_127_125_256

private theorem box_126_126_256 : Covered .onePlane ⟨126, 126, 256⟩ :=
  .split box_252_252_512 box_252_253_512 box_253_252_512 box_253_253_512

private theorem box_63_63_128 : Covered .onePlane ⟨63, 63, 128⟩ :=
  .split box_126_126_256 box_126_127_256 box_127_126_256 box_127_127_256

private theorem box_31_31_64 : Covered .onePlane ⟨31, 31, 64⟩ :=
  .split box_62_62_128 box_62_63_128 box_63_62_128 box_63_63_128

private theorem box_15_15_32 : Covered .onePlane ⟨15, 15, 32⟩ :=
  .split box_30_30_64 box_30_31_64 box_31_30_64 box_31_31_64

private theorem box_7_7_16 : Covered .onePlane ⟨7, 7, 16⟩ :=
  .split box_14_14_32 box_14_15_32 box_15_14_32 box_15_15_32

private theorem box_3_3_8 : Covered .onePlane ⟨3, 3, 8⟩ :=
  .split box_6_6_16 box_6_7_16 box_7_6_16 box_7_7_16

private theorem box_1_1_4 : Covered .onePlane ⟨1, 1, 4⟩ :=
  .split box_2_2_8 box_2_3_8 box_3_2_8 box_3_3_8

private theorem box_0_0_2 : Covered .onePlane ⟨0, 0, 2⟩ :=
  .split box_0_0_4 box_0_1_4 box_1_0_4 box_1_1_4

private theorem box_4_2_8 : Covered .onePlane ⟨4, 2, 8⟩ :=
  .split box_8_4_16 box_8_5_16 box_9_4_16 box_9_5_16

private theorem box_16_13_32 : Covered .onePlane ⟨16, 13, 32⟩ :=
  .split box_32_26_64 box_32_27_64 box_33_26_64 box_33_27_64

private theorem box_17_13_32 : Covered .onePlane ⟨17, 13, 32⟩ :=
  .split box_34_26_64 box_34_27_64 box_35_26_64 box_35_27_64

private theorem box_8_6_16 : Covered .onePlane ⟨8, 6, 16⟩ :=
  .split box_16_12_32 box_16_13_32 box_17_12_32 box_17_13_32

private theorem box_32_29_64 : Covered .onePlane ⟨32, 29, 64⟩ :=
  .split box_64_58_128 box_64_59_128 box_65_58_128 box_65_59_128

private theorem box_33_28_64 : Covered .onePlane ⟨33, 28, 64⟩ :=
  .split box_66_56_128 box_66_57_128 box_67_56_128 box_67_57_128

private theorem box_66_59_128 : Covered .onePlane ⟨66, 59, 128⟩ :=
  .split box_132_118_256 box_132_119_256 box_133_118_256 box_133_119_256

private theorem box_67_58_128 : Covered .onePlane ⟨67, 58, 128⟩ :=
  .split box_134_116_256 box_134_117_256 box_135_116_256 box_135_117_256

private theorem box_67_59_128 : Covered .onePlane ⟨67, 59, 128⟩ :=
  .split box_134_118_256 box_134_119_256 box_135_118_256 box_135_119_256

private theorem box_33_29_64 : Covered .onePlane ⟨33, 29, 64⟩ :=
  .split box_66_58_128 box_66_59_128 box_67_58_128 box_67_59_128

private theorem box_16_14_32 : Covered .onePlane ⟨16, 14, 32⟩ :=
  .split box_32_28_64 box_32_29_64 box_33_28_64 box_33_29_64

private theorem box_129_123_256 : Covered .onePlane ⟨129, 123, 256⟩ :=
  .split box_258_246_512 box_258_247_512 box_259_246_512 box_259_247_512

private theorem box_64_61_128 : Covered .onePlane ⟨64, 61, 128⟩ :=
  .split box_128_122_256 box_128_123_256 box_129_122_256 box_129_123_256

private theorem box_65_60_128 : Covered .onePlane ⟨65, 60, 128⟩ :=
  .split box_130_120_256 box_130_121_256 box_131_120_256 box_131_121_256

private theorem box_130_122_256 : Covered .onePlane ⟨130, 122, 256⟩ :=
  .split box_260_244_512 box_260_245_512 box_261_244_512 box_261_245_512

private theorem box_65_61_128 : Covered .onePlane ⟨65, 61, 128⟩ :=
  .split box_130_122_256 box_130_123_256 box_131_122_256 box_131_123_256

private theorem box_32_30_64 : Covered .onePlane ⟨32, 30, 64⟩ :=
  .split box_64_60_128 box_64_61_128 box_65_60_128 box_65_61_128

private theorem box_128_124_256 : Covered .onePlane ⟨128, 124, 256⟩ :=
  .split box_256_248_512 box_256_249_512 box_257_248_512 box_257_249_512

private theorem box_64_62_128 : Covered .onePlane ⟨64, 62, 128⟩ :=
  .split box_128_124_256 box_128_125_256 box_129_124_256 box_129_125_256

private theorem box_32_31_64 : Covered .onePlane ⟨32, 31, 64⟩ :=
  .split box_64_62_128 box_64_63_128 box_65_62_128 box_65_63_128

private theorem box_132_121_256 : Covered .onePlane ⟨132, 121, 256⟩ :=
  .split box_264_242_512 box_264_243_512 box_265_242_512 box_265_243_512

private theorem box_66_60_128 : Covered .onePlane ⟨66, 60, 128⟩ :=
  .split box_132_120_256 box_132_121_256 box_133_120_256 box_133_121_256

private theorem box_33_30_64 : Covered .onePlane ⟨33, 30, 64⟩ :=
  .split box_66_60_128 box_66_61_128 box_67_60_128 box_67_61_128

private theorem box_16_15_32 : Covered .onePlane ⟨16, 15, 32⟩ :=
  .split box_32_30_64 box_32_31_64 box_33_30_64 box_33_31_64

private theorem box_34_28_64 : Covered .onePlane ⟨34, 28, 64⟩ :=
  .split box_68_56_128 box_68_57_128 box_69_56_128 box_69_57_128

private theorem box_68_58_128 : Covered .onePlane ⟨68, 58, 128⟩ :=
  .split box_136_116_256 box_136_117_256 box_137_116_256 box_137_117_256

private theorem box_69_58_128 : Covered .onePlane ⟨69, 58, 128⟩ :=
  .split box_138_116_256 box_138_117_256 box_139_116_256 box_139_117_256

private theorem box_34_29_64 : Covered .onePlane ⟨34, 29, 64⟩ :=
  .split box_68_58_128 box_68_59_128 box_69_58_128 box_69_59_128

private theorem box_35_28_64 : Covered .onePlane ⟨35, 28, 64⟩ :=
  .split box_70_56_128 box_70_57_128 box_71_56_128 box_71_57_128

private theorem box_17_14_32 : Covered .onePlane ⟨17, 14, 32⟩ :=
  .split box_34_28_64 box_34_29_64 box_35_28_64 box_35_29_64

private theorem box_17_15_32 : Covered .onePlane ⟨17, 15, 32⟩ :=
  .split box_34_30_64 box_34_31_64 box_35_30_64 box_35_31_64

private theorem box_8_7_16 : Covered .onePlane ⟨8, 7, 16⟩ :=
  .split box_16_14_32 box_16_15_32 box_17_14_32 box_17_15_32

private theorem box_37_27_64 : Covered .onePlane ⟨37, 27, 64⟩ :=
  .split box_74_54_128 box_74_55_128 box_75_54_128 box_75_55_128

private theorem box_18_13_32 : Covered .onePlane ⟨18, 13, 32⟩ :=
  .split box_36_26_64 box_36_27_64 box_37_26_64 box_37_27_64

private theorem box_38_27_64 : Covered .onePlane ⟨38, 27, 64⟩ :=
  .split box_76_54_128 box_76_55_128 box_77_54_128 box_77_55_128

private theorem box_39_26_64 : Covered .onePlane ⟨39, 26, 64⟩ :=
  .split box_78_52_128 box_78_53_128 box_79_52_128 box_79_53_128

private theorem box_19_13_32 : Covered .onePlane ⟨19, 13, 32⟩ :=
  .split box_38_26_64 box_38_27_64 box_39_26_64 box_39_27_64

private theorem box_9_6_16 : Covered .onePlane ⟨9, 6, 16⟩ :=
  .split box_18_12_32 box_18_13_32 box_19_12_32 box_19_13_32

private theorem box_36_28_64 : Covered .onePlane ⟨36, 28, 64⟩ :=
  .split box_72_56_128 box_72_57_128 box_73_56_128 box_73_57_128

private theorem box_18_14_32 : Covered .onePlane ⟨18, 14, 32⟩ :=
  .split box_36_28_64 box_36_29_64 box_37_28_64 box_37_29_64

private theorem box_19_14_32 : Covered .onePlane ⟨19, 14, 32⟩ :=
  .split box_38_28_64 box_38_29_64 box_39_28_64 box_39_29_64

private theorem box_9_7_16 : Covered .onePlane ⟨9, 7, 16⟩ :=
  .split box_18_14_32 box_18_15_32 box_19_14_32 box_19_15_32

private theorem box_4_3_8 : Covered .onePlane ⟨4, 3, 8⟩ :=
  .split box_8_6_16 box_8_7_16 box_9_6_16 box_9_7_16

private theorem box_40_26_64 : Covered .onePlane ⟨40, 26, 64⟩ :=
  .split box_80_52_128 box_80_53_128 box_81_52_128 box_81_53_128

private theorem box_20_13_32 : Covered .onePlane ⟨20, 13, 32⟩ :=
  .split box_40_26_64 box_40_27_64 box_41_26_64 box_41_27_64

private theorem box_10_6_16 : Covered .onePlane ⟨10, 6, 16⟩ :=
  .split box_20_12_32 box_20_13_32 box_21_12_32 box_21_13_32

private theorem box_5_3_8 : Covered .onePlane ⟨5, 3, 8⟩ :=
  .split box_10_6_16 box_10_7_16 box_11_6_16 box_11_7_16

private theorem box_2_1_4 : Covered .onePlane ⟨2, 1, 4⟩ :=
  .split box_4_2_8 box_4_3_8 box_5_2_8 box_5_3_8

private theorem box_1_0_2 : Covered .onePlane ⟨1, 0, 2⟩ :=
  .split box_2_0_4 box_2_1_4 box_3_0_4 box_3_1_4

private theorem box_8_8_16 : Covered .onePlane ⟨8, 8, 16⟩ :=
  .split box_16_16_32 box_16_17_32 box_17_16_32 box_17_17_32

private theorem box_9_8_16 : Covered .onePlane ⟨9, 8, 16⟩ :=
  .split box_18_16_32 box_18_17_32 box_19_16_32 box_19_17_32

private theorem box_4_4_8 : Covered .onePlane ⟨4, 4, 8⟩ :=
  .split box_8_8_16 box_8_9_16 box_9_8_16 box_9_9_16

private theorem box_2_2_4 : Covered .onePlane ⟨2, 2, 4⟩ :=
  .split box_4_4_8 box_4_5_8 box_5_4_8 box_5_5_8

private theorem box_1_1_2 : Covered .onePlane ⟨1, 1, 2⟩ :=
  .split box_2_2_4 box_2_3_4 box_3_2_4 box_3_3_4

private theorem box_0_0_1 : Covered .onePlane ⟨0, 0, 1⟩ :=
  .split box_0_0_2 box_0_1_2 box_1_0_2 box_1_1_2

/-- Kernel-checked cover of all 10,408 terminal boxes. -/
theorem onePlane_covered : Covered .onePlane Dichotomy.Box.root := box_0_0_1

end SquarePacking.CubePacking.SixFace
