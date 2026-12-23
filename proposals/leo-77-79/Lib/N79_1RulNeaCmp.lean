import IGBlueprint.Lib.N79_1RulHldDet
import IGBlueprint.Lib.N79_1RulLocMea
import IGBlueprint.Lib.N80_3FinGrwCom

/-!
# `NeatStep`: components of the strip off all translates, read in the window

`Rm f M`: the open strip off all translates of the line `f`. `comp_free`: a component of a larger set which lies in the gap between `f` and
its next translate is a component of `Rm f M`. `comp_image`: the reading of a component of `Rm f M` is a component of the window off the line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1Rul.Nea

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1RulHld
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below Gap bijOn_gap exp_deck Slit)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1PosSta (E cover map_facts)

variable {I : AnnularCut} {A : Curve} {f : ℝ → ℂ} {M : ℝ}

/-- The open strip off all translates of the line. -/
def Rm (f : ℝ → ℂ) (M : ℝ) : Set ℂ := {z | z.re ∈ Ioo 0 M ∧ ∀ n : ℤ, z ∉ range (deck n ∘ f)}

/-- The gap misses all translates of the line. -/
theorem gap_free (hf : ProperLine f) (h : Below f (deck 1 ∘ f)) {z : ℂ} (hz : z ∈ Gap f (deck 1 ∘ f)) (n : ℤ) :
    z ∉ range (deck n ∘ f) := by
  rintro ⟨t, rfl⟩
  refine (bijOn_gap hf h).mapsTo hz (Or.inr ⟨f t, ⟨t, rfl⟩, ?_⟩)
  exact (exp_deck n (f t)).symm

/-- The gap has at most one point over each point. -/
theorem gap_inj (hf : ProperLine f) (h : Below f (deck 1 ∘ f)) {z : ℂ} {n : ℤ} (hz : z ∈ Gap f (deck 1 ∘ f))
    (hz' : deck n z ∈ Gap f (deck 1 ∘ f)) : deck n z = z :=
  (bijOn_gap hf h).injOn hz' hz (exp_deck n z)

/-- A component of a larger set in the gap is a component of `Rm f M`. -/
theorem comp_free (hf : ProperLine f) (h : Below f (deck 1 ∘ f)) {O U : Set ℂ} (hO : ∀ z ∈ O, z.re ∈ Ioo 0 M) (hR : Rm f M ⊆ O)
    (hU : IsComp O U) (hG : U ⊆ Gap f (deck 1 ∘ f)) : IsComp (Rm f M) U := by
  obtain ⟨z, hz, rfl⟩ := hU
  have hsub : connectedComponentIn O z ⊆ Rm f M := fun w hw =>
    ⟨hO w (connectedComponentIn_subset _ _ hw), gap_free hf h (hG hw)⟩
  have hzz := mem_connectedComponentIn hz
  exact ⟨z, hsub hzz, Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn hzz hsub)
    (connectedComponentIn_mono z hR)⟩

theorem deck_mem_Rm {z : ℂ} (hz : z ∈ Rm f M) (j : ℤ) : deck j z ∈ Rm f M := by
  refine ⟨by simpa [deck] using hz.1, ?_⟩
  rintro n ⟨t, ht⟩
  refine hz.2 (n - j) ⟨t, ?_⟩
  have h : deck n (f t) = deck j z := ht
  show deck (n - j) (f t) = z
  have e : deck (n - j) (f t) = deck n (f t) - fullTurn * j * Complex.I := by simp only [deck]; push_cast; ring
  rw [e, h]; simp only [deck]; ring

theorem isOpen_image (hI : I.marked) {U : Set ℂ} (hU : IsOpen U) (hs : U ⊆ I.openStrip) : IsOpen (E I '' U) := by
  have hE := cover hI
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨r, hr, hsub, hi⟩ := hE.exists_ball (hs hw)
  obtain ⟨r', hr', hsub'⟩ := Metric.isOpen_iff.1 hU w hw
  have h1 : ball w (min r r') ⊆ ball w r := ball_subset_ball (min_le_left _ _)
  have ho := QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball (hE.diff.mono (h1.trans hsub)) (hi.mono h1)
  exact mem_of_superset (ho.mem_nhds (mem_image_of_mem _ (mem_ball_self (lt_min hr hr'))))
    (image_mono ((ball_subset_ball (min_le_right _ _)).trans hsub'))

/-- **A component of the strip off all translates is read as a component of the window off the line.** -/
theorem comp_image (hI : I.marked) {S U : Set ℂ} (hSo : IsOpen S) (hS : ∀ z ∈ I.openStrip, E I z ∈ S ↔ z ∈ Rm f I.modulus)
    (hSI : S ⊆ E I '' I.openStrip) (hU : IsComp (Rm f I.modulus) U) : IsComp S (E I '' U) := by
  have hE := cover hI
  have hcont : ContinuousOn (E I) I.openStrip := hE.diff.continuousOn
  have hstrip : IsOpen I.openStrip := isOpen_Ioo.preimage Complex.continuous_re
  have hRo : IsOpen (Rm f I.modulus) := by
    have : Rm f I.modulus = I.openStrip ∩ E I ⁻¹' S := by
      ext z; exact ⟨fun h => ⟨h.1, (hS z h.1).2 h⟩, fun h => (hS z h.1).1 h.2⟩
    rw [this]; exact hcont.isOpen_inter_preimage hstrip hSo
  have hUo := isOpen_comp hRo hU
  obtain ⟨z, hz, rfl⟩ := hU
  set U := connectedComponentIn (Rm f I.modulus) z with hUd
  have hUR : U ⊆ Rm f I.modulus := connectedComponentIn_subset _ _
  have hUs : U ⊆ I.openStrip := fun w hw => (hUR hw).1
  have hUp : IsPreconnected U := isPreconnected_connectedComponentIn
  have hzU : z ∈ U := mem_connectedComponentIn hz
  have hUS : E I '' U ⊆ S := by rintro _ ⟨w, hw, rfl⟩; exact (hS w (hUs hw)).2 (hUR hw)
  have hzS : E I z ∈ S := hUS ⟨z, hzU, rfl⟩
  refine ⟨E I z, hzS, Subset.antisymm ((hUp.image _ (hcont.mono hUs)).subset_connectedComponentIn ⟨z, hzU, rfl⟩ hUS) ?_⟩
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (isOpen_image hI hUo hUs)
    ⟨_, mem_connectedComponentIn hzS, z, hzU, rfl⟩ ?_
  rintro w ⟨hw, hwS⟩
  obtain ⟨v, hv, rfl⟩ := hSI (connectedComponentIn_subset _ _ hwS)
  have hvR := (hS v hv).1 (connectedComponentIn_subset _ _ hwS)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hRo v hvR
  obtain ⟨_, ⟨a, ha, rfl⟩, u, hu, he⟩ := _root_.mem_closure_iff.1 hw _
    (isOpen_image hI isOpen_ball fun w hw => (hball hw).1) ⟨v, mem_ball_self hr, rfl⟩
  obtain ⟨j, hj⟩ := (map_facts hI).2.1 a (hball ha).1 u (hUs hu) he.symm
  have hj' : u = deck j a := by rw [hj]; simp only [deck, fullTurn]; push_cast; ring
  have hc : Continuous (deck j) := by unfold deck; fun_prop
  have h1 : deck j '' ball v r ⊆ U := by
    rw [hUd, connectedComponentIn_eq hu]
    refine ((convex_ball v r).isPreconnected.image _ hc.continuousOn).subset_connectedComponentIn ⟨a, ha, hj'.symm⟩ ?_
    rintro _ ⟨b, hb, rfl⟩; exact deck_mem_Rm (hball hb) j
  refine ⟨deck j v, h1 ⟨v, mem_ball_self hr, rfl⟩, ?_⟩
  show value (I.logPoint (deck j v)) = value (I.logPoint v)
  rw [I.logPoint_deck]

/-- The points of the window off the line. -/
theorem off_spec (hI : I.marked) {e Y : ℝ} (P : Arm A e I.modulus Y) :
    IsOpen (points (off I A)) ∧ points (off I A) ⊆ E I '' I.openStrip ∧
      ∀ z ∈ I.openStrip, E I z ∈ points (off I A) ↔ z ∈ Rm (ext A) I.modulus := by
  have hread := I.logPoint_read hI
  have hcont : ContinuousOn (I.logPoint ∘ value) A.trace := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := hx
    have h1 := (N80_3Fin.Grw.cont_log hI) _ (P.re t ht)
    rw [P.run_pt ht]
    refine ContinuousWithinAt.comp (t := {w | w.re ∈ Icc 0 I.modulus}) h1 (N74_1Full.continuousAt_value' _).continuousWithinAt ?_
    rintro _ ⟨s, hs, rfl⟩; exact P.re s hs
  have hset : IsOpen (pt ⁻¹' (I.region \ (I.logPoint ∘ value) '' A.trace)) := by
    have h1 : IsOpen (pt ⁻¹' I.region) := by rw [← (map_facts hI).2.2]; exact (cover hI).isOpen_image
    have h2 : IsClosed ((I.logPoint ∘ value) '' A.trace) :=
      ((isClosed_trace A).isCompact.image_of_continuousOn hcont).isClosed
    exact h1.inter (h2.isOpen_compl.preimage OnePoint.continuous_coe)
  have hpts : points (off I A) = pt ⁻¹' (I.region \ (I.logPoint ∘ value) '' A.trace) := hset.interior_eq
  rw [hpts]
  refine ⟨hset, fun z hz => ?_, fun z hz => ?_⟩
  · rw [(map_facts hI).2.2]; exact hz.1
  have e1 : pt (E I z) = I.logPoint z := hread.1 z hz
  have hzr : pt (E I z) ∈ I.region := by
    have : E I z ∈ pt ⁻¹' I.region := by rw [← (map_facts hI).2.2]; exact ⟨z, hz, rfl⟩
    exact this
  constructor
  · rintro ⟨-, h⟩
    refine ⟨hz, ?_⟩
    rintro n ⟨t, ht⟩
    have ht : deck n (ext A t) = z := ht
    have hre : (ext A t).re = z.re := by rw [← ht]; simp [deck]
    refine h ⟨pt (ext A t), ?_, ?_⟩
    · rcases P.range_iff.1 ⟨t, rfl⟩ with h | h | h
      · linarith [hz.1, h.1]
      · exact h
      · linarith [hz.2, h.1]
    · show I.logPoint (ext A t) = pt (E I z)
      rw [e1, ← ht, I.logPoint_deck]
  · rintro ⟨-, h⟩
    refine ⟨hzr, ?_⟩
    rintro ⟨x, hx, he⟩
    obtain ⟨v, rfl⟩ := exists_pt (fun h => P.pole (h ▸ hx) : x ≠ pole)
    have he : I.logPoint v = I.logPoint z := he.trans e1
    have hv : v ∈ I.openStrip := Loc.strip_of_region hI (by rw [he, ← e1]; exact hzr)
    obtain ⟨n, hn⟩ := hread.2 z hz v hv he.symm
    obtain ⟨t, ht⟩ := P.range_iff.2 (Or.inr (Or.inl hx))
    exact h n ⟨t, by rw [hn, ← ht]; rfl⟩

end IGBlueprint.Lib.N79_1Rul.Nea
