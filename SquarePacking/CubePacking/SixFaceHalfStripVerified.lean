module

public import SquarePacking.CubePacking.SixFaceCertificate

/-! # Half-strip orientation certificate

The strings give a preorder traversal of the four dyadic children. Each
terminal symbol is checked by exact arithmetic in the Lean kernel.
-/

@[expose] public section

namespace SquarePacking.CubePacking.SixFace

set_option maxRecDepth 10000

private theorem box_0_0_4 : Covered .halfStrip ⟨0, 0, 4⟩ :=
  covered_of_replay (n := 7) (input := "+N+OONO+NNFF+FFFF".toList)
    (rest := []) (by decide +kernel)

private theorem box_0_1_4 : Covered .halfStrip ⟨0, 1, 4⟩ :=
  covered_of_replay (n := 7) (input := "+OO+OOFOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_1_0_4 : Covered .halfStrip ⟨1, 0, 4⟩ :=
  covered_of_replay (n := 7) (input :=
      "++FFFF+FF+FFFF+FFF+DDDD++FFAA+FFAA+AAAA+AAAA++FAAA++DDAD+DDDD+ADAA+DDDD+\
       Aĵĵĵ+Ĵ+ADADĵ+AAAA".toList)
    (rest := []) (by decide +kernel)

private theorem box_2_2_8 : Covered .halfStrip ⟨2, 2, 8⟩ :=
  covered_of_replay (n := 6) (input :=
      "++FFF+DDDD+OO+OODOO++DDDD+DDDD+DDDD+DDDD++DDDD+OODO+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_2_3_8 : Covered .halfStrip ⟨2, 3, 8⟩ :=
  covered_of_replay (n := 6) (input := "+OO+OO+OODOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_6_4_16 : Covered .halfStrip ⟨6, 4, 16⟩ :=
  covered_of_replay (n := 5) (input := "++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_6_5_16 : Covered .halfStrip ⟨6, 5, 16⟩ :=
  covered_of_replay (n := 5) (input := "++DDDD+DDD+DDDD+DDD+DDDD++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_7_4_16 : Covered .halfStrip ⟨7, 4, 16⟩ :=
  covered_of_replay (n := 5) (input := "++DDDD+DDDD+DDAD+D+DDDD+DDDDĲ".toList)
    (rest := []) (by decide +kernel)

private theorem box_7_5_16 : Covered .halfStrip ⟨7, 5, 16⟩ :=
  covered_of_replay (n := 5) (input :=
      "++D+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+\
       DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_6_6_16 : Covered .halfStrip ⟨6, 6, 16⟩ :=
  covered_of_replay (n := 5) (input :=
      "+++DDDD+OODO+DDDD+DDDD+OO+OODOO++DDDD+DDDD+DDDD+DDDD++DDDD+OODO+DDDD+DDD\
       D".toList)
    (rest := []) (by decide +kernel)

private theorem box_6_7_16 : Covered .halfStrip ⟨6, 7, 16⟩ :=
  covered_of_replay (n := 5) (input := "+OO+OO+OO+OODOOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_14_12_32 : Covered .halfStrip ⟨14, 12, 32⟩ :=
  covered_of_replay (n := 4) (input := "++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_14_13_32 : Covered .halfStrip ⟨14, 13, 32⟩ :=
  covered_of_replay (n := 4) (input :=
      "++DDDD+D+DDDD+DDDD+DDDD+D+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_15_12_32 : Covered .halfStrip ⟨15, 12, 32⟩ :=
  covered_of_replay (n := 4) (input := "++DDDD+DDD+DDDD+DDD+DDDD++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_15_13_32 : Covered .halfStrip ⟨15, 13, 32⟩ :=
  covered_of_replay (n := 4) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+D\
       DDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_14_14_32 : Covered .halfStrip ⟨14, 14, 32⟩ :=
  covered_of_replay (n := 4) (input :=
      "+++DDDD+OODO+DDDD+DDDD+OO+OODOO++DDDD+DDDD+DDDD+DDDD++DDDD+OODO+DDDD+DDD\
       D".toList)
    (rest := []) (by decide +kernel)

private theorem box_14_15_32 : Covered .halfStrip ⟨14, 15, 32⟩ :=
  covered_of_replay (n := 4) (input := "+OO+OO+OODOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_30_28_64 : Covered .halfStrip ⟨30, 28, 64⟩ :=
  covered_of_replay (n := 3) (input := "++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_30_29_64 : Covered .halfStrip ⟨30, 29, 64⟩ :=
  covered_of_replay (n := 3) (input := "++DDDD+DDD+DDDD+DDD+DDDD++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_31_28_64 : Covered .halfStrip ⟨31, 28, 64⟩ :=
  covered_of_replay (n := 3) (input := "++DDDD+DDD+DDDD+DDD+DDDD++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_31_29_64 : Covered .halfStrip ⟨31, 29, 64⟩ :=
  covered_of_replay (n := 3) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+D\
       CCC+DCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_15_15_32 : Covered .halfStrip ⟨15, 15, 32⟩ :=
  covered_of_replay (n := 4) (input :=
      "++++DDDD+OODO+DDDD+DDDD+OO+OODOO++DDDD+DDDD+DDDD+DDDC++DDDC+OOCO+CCCC+CC\
       CC+OO+OOCOO+++DDDC+CCCC+DCCC+CCCC++CCCCCCC++CCCCCCC+CCCC++CCCCCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_0_1_2 : Covered .halfStrip ⟨0, 1, 2⟩ :=
  covered_of_replay (n := 8) (input := "+OO+OO+OO+OO+OO+OOCOOOOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_2_0_4 : Covered .halfStrip ⟨2, 0, 4⟩ :=
  covered_of_replay (n := 7) (input :=
      "+++AA+AAAAĵ+ĵĵĵĵ++AAAAĵ+AAAAĵ+ĵĵĵĵ++ĵĵĵĵ+ĵĴĵĵ+ĵĵĵĵ+ĵĵĵ+AAAA+++AAAAĵ+AAAA\
       ĵ+ĵĵĵĵ++AAAAĵOO+ĵĵOO++ĵĵĵĵ++AAAA+AĵAĵ+AAAA+ĵĵĵĵ+ĵĵOO++AĵOO+ĵOOOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_4_2_8 : Covered .halfStrip ⟨4, 2, 8⟩ :=
  covered_of_replay (n := 6) (input :=
      "++ĳ+ĳĲĳĲ+AAAA+Aĳĳĳ+++DDDD+DDDDĲ+DDDD++DDDD+DDDD+DDDD+Dİ+DDDDİ+Ĳ+DDDDĳĲ++\
       DDDı+ıİıİı+ıııı++AĵAĵ+ĵĳĵĵ+ĵĵĵĵ+ĵĵĵĵ++ĳĲĳĳ++ĳĲĳĲ+ĲıĲĲ+ĳĳĳĳ+ĲĲĳĲ+ĵĳĵĵ++Aĳ\
       AA+ĳĳĳĳ+AAAA+AĳAĳ".toList)
    (rest := []) (by decide +kernel)

private theorem box_16_12_32 : Covered .halfStrip ⟨16, 12, 32⟩ :=
  covered_of_replay (n := 4) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDDİ+DDDD++DDDD+DDDD+\
       DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_16_13_32 : Covered .halfStrip ⟨16, 13, 32⟩ :=
  covered_of_replay (n := 4) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+D+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+\
       DDD+DDDD++D+DDDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+D\
       DDD+DDDD+DDDC".toList)
    (rest := []) (by decide +kernel)

private theorem box_17_12_32 : Covered .halfStrip ⟨17, 12, 32⟩ :=
  covered_of_replay (n := 4) (input := "++İ+DDDDİİ++DDDD+DDDD+DDDDį+İİİİ++DDDDįİį".toList)
    (rest := []) (by decide +kernel)

private theorem box_34_26_64 : Covered .halfStrip ⟨34, 26, 64⟩ :=
  covered_of_replay (n := 3) (input := "++DDDD+D+DDDD+DDDD+DDDD+DįDį++DDDD+DDDD+DDDD+DDDD".toList)
    (rest := []) (by decide +kernel)

private theorem box_34_27_64 : Covered .halfStrip ⟨34, 27, 64⟩ :=
  covered_of_replay (n := 3) (input :=
      "+++DDDDĮ+DDDDĮ++DDDD+DCCC+DCCC+CCCC++DDDDĮ+DDDDĮ++CCCC+CCCCĮC".toList)
    (rest := []) (by decide +kernel)

private theorem box_35_26_64 : Covered .halfStrip ⟨35, 26, 64⟩ :=
  covered_of_replay (n := 3) (input := "++įįįį+į+DDDDį+DDDC+įįįį+įįįį".toList)
    (rest := []) (by decide +kernel)

private theorem box_35_27_64 : Covered .halfStrip ⟨35, 27, 64⟩ :=
  covered_of_replay (n := 3) (input := "+++DCDCĮ+CCCCĮ+CCCC++CCCCCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_32_28_64 : Covered .halfStrip ⟨32, 28, 64⟩ :=
  covered_of_replay (n := 3) (input :=
      "+++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+DDDD+DDDD+DDDD++DDDD+D\
       DDC+DDDC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_32_29_64 : Covered .halfStrip ⟨32, 29, 64⟩ :=
  covered_of_replay (n := 3) (input := "+++DDDD+DCCC+DCDC+CCCC++CCCCCCC++CCCCC+CCCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_33_28_64 : Covered .halfStrip ⟨33, 28, 64⟩ :=
  covered_of_replay (n := 3) (input :=
      "+++DDDD+DDDD+DDDD+DCCC++DCCC+CCCC+CCCCC++DCDC+CCCC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_33_29_64 : Covered .halfStrip ⟨33, 29, 64⟩ :=
  covered_of_replay (n := 3) (input := "++CCCC+CCCC+CCCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_16_15_32 : Covered .halfStrip ⟨16, 15, 32⟩ :=
  covered_of_replay (n := 4) (input := "+++CCCCC+CCCCC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_17_14_32 : Covered .halfStrip ⟨17, 14, 32⟩ :=
  covered_of_replay (n := 4) (input := "++++CCCCCCC+CCCC+CCCC+CCCC+CCCC++CCCCCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_17_15_32 : Covered .halfStrip ⟨17, 15, 32⟩ :=
  covered_of_replay (n := 4) (input := "++CCCC+CCCC+CCCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_18_12_32 : Covered .halfStrip ⟨18, 12, 32⟩ :=
  covered_of_replay (n := 4) (input := "++ıİıı+İ+İİİİİİ+ııĲı+İ+ıİıİı+ıııı".toList)
    (rest := []) (by decide +kernel)

private theorem box_18_13_32 : Covered .halfStrip ⟨18, 13, 32⟩ :=
  covered_of_replay (n := 4) (input :=
      "+++İįİį+įįįC+İİİİ+įCCC++CCCC+CCCC+CCCCC++İİİİ+CCCC+İCıC+CCCC++CCCCC+CCCC\
       C".toList)
    (rest := []) (by decide +kernel)

private theorem box_19_12_32 : Covered .halfStrip ⟨19, 12, 32⟩ :=
  covered_of_replay (n := 4) (input := "++ĲĲĲĲ+ı+ıııı+ĲĲĲĲ+ĲıĲC+ĳĲĳĳ+Ĳ+ĲCĲCĲ+ĳCĳC".toList)
    (rest := []) (by decide +kernel)

private theorem box_19_13_32 : Covered .halfStrip ⟨19, 13, 32⟩ :=
  covered_of_replay (n := 4) (input :=
      "+++CCCC+CCCC+CCCC+CCCC+CCCC++CCCC+CCCC+CCCC+CCCC+CCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_9_7_16 : Covered .halfStrip ⟨9, 7, 16⟩ :=
  covered_of_replay (n := 5) (input :=
      "+++CCCC+CCCC+CCCC+CCCC++CCCCC+CCCCC++CCCC+CCCC+CCCC+CCCC++CCCCC+CCCCC".toList)
    (rest := []) (by decide +kernel)

private theorem box_5_2_8 : Covered .halfStrip ⟨5, 2, 8⟩ :=
  covered_of_replay (n := 6) (input :=
      "+++ĵĵĵĵ+ĵĵĵĵ+ĵĵĵĵ+ĵĵĵĵ++ĵĵĵĵ++AAAA+AĵAĵ+AAAA+ĵĵĵĵ+ĵĵOO++AAOO+ĵĵOOOOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_5_3_8 : Covered .halfStrip ⟨5, 3, 8⟩ :=
  covered_of_replay (n := 6) (input :=
      "++++ĳĳĵĳ+ĳ+CCCC+AAAA+CCCC+ĵĵĵĵ++AAAA+CCCCĵ+COOO+++CCCC+CCCC+CCCC+CCCC+CC\
       CC++CCCC+CCOOOO+COOOOO+++CCCC+CCOOOOOOOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_3_0_4 : Covered .halfStrip ⟨3, 0, 4⟩ :=
  covered_of_replay (n := 7) (input := "O".toList)
    (rest := []) (by decide +kernel)

private theorem box_3_1_4 : Covered .halfStrip ⟨3, 1, 4⟩ :=
  covered_of_replay (n := 7) (input := "O".toList)
    (rest := []) (by decide +kernel)

private theorem box_1_1_2 : Covered .halfStrip ⟨1, 1, 2⟩ :=
  covered_of_replay (n := 8) (input :=
      "++++++CCCC+OOCO+CCCCC+OOCO+CCCC+CCCC+OO+OOCOO++CCCC+CCCC+CCCO+COOO++CCCO\
       +OOOOOO+OOOOOOOOO".toList)
    (rest := []) (by decide +kernel)

private theorem box_3_2_8 : Covered .halfStrip ⟨3, 2, 8⟩ :=
  .split box_6_4_16 box_6_5_16 box_7_4_16 box_7_5_16

private theorem box_7_6_16 : Covered .halfStrip ⟨7, 6, 16⟩ :=
  .split box_14_12_32 box_14_13_32 box_15_12_32 box_15_13_32

private theorem box_15_14_32 : Covered .halfStrip ⟨15, 14, 32⟩ :=
  .split box_30_28_64 box_30_29_64 box_31_28_64 box_31_29_64

private theorem box_7_7_16 : Covered .halfStrip ⟨7, 7, 16⟩ :=
  .split box_14_14_32 box_14_15_32 box_15_14_32 box_15_15_32

private theorem box_3_3_8 : Covered .halfStrip ⟨3, 3, 8⟩ :=
  .split box_6_6_16 box_6_7_16 box_7_6_16 box_7_7_16

private theorem box_1_1_4 : Covered .halfStrip ⟨1, 1, 4⟩ :=
  .split box_2_2_8 box_2_3_8 box_3_2_8 box_3_3_8

private theorem box_0_0_2 : Covered .halfStrip ⟨0, 0, 2⟩ :=
  .split box_0_0_4 box_0_1_4 box_1_0_4 box_1_1_4

private theorem box_17_13_32 : Covered .halfStrip ⟨17, 13, 32⟩ :=
  .split box_34_26_64 box_34_27_64 box_35_26_64 box_35_27_64

private theorem box_8_6_16 : Covered .halfStrip ⟨8, 6, 16⟩ :=
  .split box_16_12_32 box_16_13_32 box_17_12_32 box_17_13_32

private theorem box_16_14_32 : Covered .halfStrip ⟨16, 14, 32⟩ :=
  .split box_32_28_64 box_32_29_64 box_33_28_64 box_33_29_64

private theorem box_8_7_16 : Covered .halfStrip ⟨8, 7, 16⟩ :=
  .split box_16_14_32 box_16_15_32 box_17_14_32 box_17_15_32

private theorem box_9_6_16 : Covered .halfStrip ⟨9, 6, 16⟩ :=
  .split box_18_12_32 box_18_13_32 box_19_12_32 box_19_13_32

private theorem box_4_3_8 : Covered .halfStrip ⟨4, 3, 8⟩ :=
  .split box_8_6_16 box_8_7_16 box_9_6_16 box_9_7_16

private theorem box_2_1_4 : Covered .halfStrip ⟨2, 1, 4⟩ :=
  .split box_4_2_8 box_4_3_8 box_5_2_8 box_5_3_8

private theorem box_1_0_2 : Covered .halfStrip ⟨1, 0, 2⟩ :=
  .split box_2_0_4 box_2_1_4 box_3_0_4 box_3_1_4

private theorem box_0_0_1 : Covered .halfStrip ⟨0, 0, 1⟩ :=
  .split box_0_0_2 box_0_1_2 box_1_0_2 box_1_1_2

/-- Kernel-checked cover of all 2,044 terminal boxes. -/
theorem halfStrip_covered : Covered .halfStrip Dichotomy.Box.root := box_0_0_1

end SquarePacking.CubePacking.SixFace
