module

public import SquarePacking.Finite.Measure

/-! # Minimum sides from density certificates and cited lower bounds

The integer side field has eight decimal places. The final flag distinguishes the
15 boards with local witnesses from the 32 lower bounds used from the literature.
The verifier input comparison checks all three fields of every row.
-/

@[expose] public section
namespace SquarePacking.Finite

structure Endpoint where
  count : ℕ
  scaled : ℕ
  certified : Bool
  deriving DecidableEq

/-- The rows from k²+1 through (k+1)²−5 for k = 6, 7, 8, 9. -/
def gridEndpoints : List Endpoint :=
  [⟨37, 650000000, true⟩, ⟨38, 657790000, false⟩, ⟨39, 666347001, false⟩,
    ⟨40, 673536000, false⟩, ⟨41, 680288000, false⟩, ⟨42, 687290000, true⟩,
    ⟨43, 694290000, false⟩, ⟨44, 700000000, false⟩, ⟨50, 743750000, true⟩,
    ⟨51, 750000000, true⟩, ⟨52, 756275000, false⟩, ⟨53, 763799749, false⟩,
    ⟨54, 769675300, false⟩, ⟨55, 774668580, false⟩, ⟨56, 782104907, false⟩,
    ⟨57, 788733431, false⟩, ⟨58, 795175900, false⟩, ⟨59, 800000000, false⟩,
    ⟨65, 836660200, true⟩, ⟨66, 844500000, true⟩, ⟨67, 850000000, true⟩,
    ⟨68, 854574600, false⟩, ⟨69, 863921800, false⟩, ⟨70, 867637800, false⟩,
    ⟨71, 873393800, false⟩, ⟨72, 877840000, false⟩, ⟨73, 883311900, false⟩,
    ⟨74, 888820000, true⟩, ⟨75, 895306500, false⟩, ⟨76, 900000000, false⟩,
    ⟨82, 934597700, false⟩, ⟨83, 938300000, true⟩, ⟨84, 945000000, true⟩,
    ⟨85, 950000000, true⟩, ⟨86, 954166800, false⟩, ⟨87, 959415500, false⟩,
    ⟨88, 964980300, false⟩, ⟨89, 970079800, false⟩, ⟨90, 979315800, false⟩,
    ⟨91, 980211200, false⟩, ⟨92, 987325800, false⟩, ⟨93, 990000000, true⟩,
    ⟨94, 997225000, false⟩, ⟨95, 1000000000, false⟩]

/-- The complete table exported for comparison with the verifier. -/
def endpoints : List Endpoint :=
  gridEndpoints ++ [⟨104, 1045000000, true⟩, ⟨105, 1050000000, true⟩, ⟨127, 1150000000, true⟩]

noncomputable def Endpoint.side (r : Endpoint) : ℝ := r.scaled / 100000000

/-- The finite measure inputs, one per strictly excluded side. -/
def Certificates : Prop :=
  ∀ r ∈ endpoints, r.certified = true → BoardCertificate r.count r.side

/-- The twelve local board certificates used to compare packings with the grid. -/
def GridCertificates : Prop :=
  ∀ r ∈ gridEndpoints, r.certified = true → BoardCertificate r.count r.side

/-- Restrict a complete set of board certificates to the grid intervals. -/
theorem Certificates.grid (h : Certificates) : GridCertificates :=
  fun r hr => h r (List.mem_append_left _ hr)

instance : Coe Certificates GridCertificates := ⟨Certificates.grid⟩

/-- The independent bounds used in the four grid intervals. -/
def CitedBounds : Prop :=
  ∀ r ∈ endpoints, r.certified = false → r.side ≤ minimumSide r.count

theorem Certificates.strict (h : Certificates) {r : Endpoint} (hr : r ∈ endpoints)
    (hc : r.certified = true) : r.side < minimumSide r.count :=
  (h r hr hc).strict

theorem Endpoint.le_minimumSide (r : Endpoint)
    (board : r.certified = true → BoardCertificate r.count r.side)
    (cited : r.certified = false → r.side ≤ minimumSide r.count) :
    r.side ≤ minimumSide r.count := by
  cases hc : r.certified with
  | false => exact cited hc
  | true => exact (board hc).strict.le

theorem endpoint_le (h : Certificates) (cited : CitedBounds) {r : Endpoint}
    (hr : r ∈ endpoints) : r.side ≤ minimumSide r.count :=
  r.le_minimumSide (h r hr) (cited r hr)

theorem Certificates.atSide (h : Certificates) {n t : ℕ} {x : ℝ}
    (hmem : (⟨n, t, true⟩ : Endpoint) ∈ endpoints)
    (he : (t : ℝ) / 100000000 = x) : BoardCertificate n x := by
  rw [← he]
  exact h _ hmem rfl

/-- The six boards used by the half-integer theorem need no cited bounds. -/
theorem Certificates.smallBoards (h : Certificates) : SmallBoards where
  n37 := h.atSide (t := 650000000) (by decide) (by norm_num)
  n51 := h.atSide (t := 750000000) (by decide) (by norm_num)
  n67 := h.atSide (t := 850000000) (by decide) (by norm_num)
  n85 := h.atSide (t := 950000000) (by decide) (by norm_num)
  n105 := h.atSide (t := 1050000000) (by decide) (by norm_num)
  n127 := h.atSide (t := 1150000000) (by decide) (by norm_num)

theorem minimumSide_fifty (h : Certificates) : 119 / 16 < minimumSide 50 :=
  (h.atSide (n := 50) (t := 743750000) (x := 119 / 16) (by decide) (by norm_num)).strict

/-- The four thresholds one tile below the half-integer exclusion count. -/
theorem minimumSide_seven_sixteenths (h : Certificates) {k : ℕ}
    (lo : 7 ≤ k) (hi : k ≤ 10) : (k : ℝ) + 7 / 16 < minimumSide (k ^ 2 + k - 6) := by
  interval_cases k
  · norm_num
    linarith [minimumSide_fifty h]
  · norm_num
    linarith [(h.atSide (n := 66) (t := 844500000) (x := 8.445) (by decide) (by norm_num)).strict]
  · norm_num
    linarith [(h.atSide (n := 84) (t := 945000000) (x := 9.45) (by decide) (by norm_num)).strict]
  · norm_num
    linarith [(h.atSide (n := 104) (t := 1045000000) (x := 10.45) (by decide) (by norm_num)).strict]

theorem minimumSide_ninety_three (h : Certificates) : 9.9 < minimumSide 93 :=
  (h.atSide (n := 93) (t := 990000000) (x := 9.9) (by decide) (by norm_num)).strict

theorem minimumWaste_at_nine_point_nine (h : Certificates) : 6.01 ≤ minimumWaste 9.9 := by
  have hn := (h.atSide (n := 93) (t := 990000000) (x := 9.9) (by decide) (by norm_num)).capacity
  have hc : (packingNumber 9.9 9.9 : ℝ) ≤ 92 := by exact_mod_cast Nat.le_of_lt_succ hn
  unfold minimumWaste
  linarith

end SquarePacking.Finite
