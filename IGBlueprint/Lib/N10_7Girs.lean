import IGBlueprint.Lib.N8_4SmallFirst
import IGBlueprint.Lib.N8_1_Dilation
import IGBlueprint.Lib.N61_1S
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N6_1Curve
import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N10_7Defs
import IGBlueprint.Lib.N8_2CutMeas

/-!
Node 10.7: the far-mark comparison used by the outward step and by the first shape step.
A word with finitely many extra marks of bounded weight at distance at least `1` from a
two-force base has, inside radius `R`, a curve law within `C R` of the law of the base.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N10_7
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.CurveBorel

/-- The base word of the outward step: the two adjacent marks, without the target. -/
def base107 (k : ℝ) (s : Side) (e : End) (u : Wall) : Word :=
  let s' := if e = .top then s.opp else s
  let b := -2 + |e.displacement u|
  let l := avoid k
  .two (s'.select b l) (s'.select l b) 0 0

/-- `w` is `w0` with at most `n` further marks on each side, at distance at least `1`,
with weights bounded by `W`. -/
def FarExt (n : ℕ) (W : ℝ) (w0 w : Word) : Prop :=
  ∃ L R : Marks, w.left = w0.left ++ L ∧ w.right = w0.right ++ R ∧
    L.length ≤ n ∧ R.length ≤ n ∧
    (∀ m ∈ L, m.1 ≤ -1 ∧ |m.2| ≤ W) ∧ (∀ m ∈ R, 1 ≤ m.1 ∧ |m.2| ≤ W)

/-- The complement of the open disk of radius `R`, with the pole. -/
def farSet107 (R : ℝ) : Set Sph := {p | p = pole ∨ ∃ z : ℂ, p = pt z ∧ R ≤ ‖z‖}

/-- The curve up to its first exit from the disk of radius `R`. -/
def stop107 (R : ℝ) (c : Curve) : Curve := c.part 0 (c.firstTime (farSet107 R))

theorem pt_mem_farSet107 (R : ℝ) (z : ℂ) : pt z ∈ farSet107 R ↔ R ≤ ‖z‖ := by
  constructor
  · rintro (h | ⟨z', h, hz⟩)
    · exact absurd h (OnePoint.coe_ne_infty z)
    · rw [OnePoint.coe_eq_coe.1 h]; exact hz
  · intro h
    exact Or.inr ⟨z, rfl, h⟩

theorem isClosed_farSet107 (R : ℝ) : IsClosed (farSet107 R) := by
  rw [← isOpen_compl_iff]
  have h : (farSet107 R)ᶜ = ((↑) : ℂ → Sph) '' {z : ℂ | ‖z‖ < R} := by
    ext p
    induction p using OnePoint.rec with
    | infty =>
      refine iff_of_false (fun h => h (Or.inl rfl)) ?_
      rintro ⟨z, -, hz⟩
      exact OnePoint.coe_ne_infty z hz
    | coe z =>
      show pt z ∉ farSet107 R ↔ _
      rw [pt_mem_farSet107, not_le]
      constructor
      · intro hz
        exact ⟨z, hz, rfl⟩
      · rintro ⟨y, hy, e⟩
        rw [← OnePoint.coe_eq_coe.1 e]; exact hy
  rw [h]
  exact OnePoint.isOpen_image_coe.2 (isOpen_lt continuous_norm continuous_const)

theorem measurable_stop107 (R : ℝ) : Measurable fun c : Curve => stop107 R c :=
  N37_3.measurable_through (isClosed_farSet107 R)

/-- What the stopped curve needs of a second stage. -/
def Agr107 (R : ℝ) (a b : Stage) : Prop :=
  ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → (∀ u ≤ t, ‖a.η u‖ ≤ R) →
    (t : ℝ≥0∞) ≤ b.life ∧ b.η t = a.η t ∧ ((t : ℝ≥0∞) = a.life → b.life = a.life)

theorem raw_of_good {a : Stage} (ha : a ∈ good) (u : unitInterval) :
    raw a u = a.fromTime u := by
  rw [raw_apply, if_pos ha]

/-- Stages which agree within radius `R` have the same stopped curve. -/
theorem stop107_eq_of_agr {R : ℝ} (hR : 0 < R) {a b : Stage} (ha : a.generated)
    (hb : b.generated) (h : Agr107 R a b) :
    stop107 R (Curve.ofRaw (raw a)) = stop107 R (Curve.ofRaw (raw b)) := by
  have hga := good_of_generated ha
  have hgb := good_of_generated hb
  have hcont : Continuous a.η := hga.1
  have h0 : a.η 0 = 0 := by
    obtain ⟨⟨h0, -, -⟩, -⟩ := ha
    exact h0
  have hfa := ha.2.2.1
  have hfb := hb.2.2.1
  set T : Set unitInterval := {u | raw a u ∈ farSet107 R} ∪ {1} with hT
  have hTc : IsClosed T :=
    ((isClosed_farSet107 R).preimage (raw a).continuous).union isClosed_singleton
  obtain ⟨τ, hτ⟩ := hTc.isCompact.exists_isLeast ⟨1, Or.inr rfl⟩
  have h1 : ∀ u : unitInterval, u < τ → raw a u ∉ farSet107 R := fun u hu hmem =>
    not_le.2 hu (hτ.2 (Or.inl hmem))
  have h2 : raw a τ ∈ farSet107 R ∨ τ = 1 := hτ.1
  have htr : ∀ t : ℝ≥0, (∀ v ≤ t, ‖a.η v‖ ≤ R) → b.η t = a.η t := by
    intro t ht
    rcases le_or_gt (t : ℝ≥0∞) a.life with hl | hl
    · exact (h t hl ht).2.1
    · have hfin : a.life ≠ ⊤ := ne_top_of_lt hl
      set L := a.life.toNNReal with hL
      have hLe : (L : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hfin
      have hLt : L ≤ t := by
        rw [← ENNReal.coe_le_coe, hLe]; exact hl.le
      obtain ⟨-, he, hlife⟩ := h L hLe.le (fun v hv => ht v (hv.trans hLt))
      have hbl : b.life = a.life := hlife hLe
      rw [hfa t hl.le, hfb t (hbl ▸ hl.le), hbl]
      exact he
  have hbound : ∀ u : unitInterval, u ≤ τ → (u : ℝ) < 1 →
      ∀ v ≤ ((u : ℝ) / (1 - u)).toNNReal, ‖a.η v‖ ≤ R := by
    intro u hu hu1 v hv
    set t := ((u : ℝ) / (1 - u)).toNNReal with ht
    have htu : (t : ℝ) = (u : ℝ) / (1 - u) :=
      Real.coe_toNNReal _ (div_nonneg u.2.1 (by linarith))
    have hlt : ∀ v : ℝ≥0, v < t → ‖a.η v‖ < R := by
      intro v hv
      have hv' : (v : ℝ) < (u : ℝ) / (1 - u) := htu ▸ NNReal.coe_lt_coe.2 hv
      have hv0 : (0 : ℝ) ≤ v := v.2
      have hden : (0 : ℝ) < 1 + v := by linarith
      set x : ℝ := (v : ℝ) / (1 + v) with hx
      have hx1 : x < 1 := by
        rw [hx, div_lt_one hden]; linarith
      have hxI : x ∈ unitInterval := ⟨div_nonneg hv0 hden.le, hx1.le⟩
      have hxu : x < (u : ℝ) := by
        rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 1 - u)] at hv'
        rw [hx, div_lt_iff₀ hden]; nlinarith
      have hxv : x / (1 - x) = (v : ℝ) := by
        have : 1 - x = 1 / (1 + v) := by
          rw [hx]; field_simp; ring
        rw [this, hx]; field_simp
      have hnm := h1 ⟨x, hxI⟩ (lt_of_lt_of_le (show (⟨x, hxI⟩ : unitInterval) < u from hxu) hu)
      rw [raw_of_good hga] at hnm
      simp only [Stage.fromTime, if_pos hx1, hxv, Real.toNNReal_coe] at hnm
      rw [pt_mem_farSet107, not_le] at hnm
      exact hnm
    rcases hv.lt_or_eq with hv | rfl
    · exact (hlt v hv).le
    rcases (zero_le : 0 ≤ t).lt_or_eq with htpos | htz
    · have hsub : closure (Iio t) ⊆ {v : ℝ≥0 | ‖a.η v‖ ≤ R} :=
        closure_minimal (fun w hw => (hlt w hw).le)
          (isClosed_le hcont.norm continuous_const)
      have hcl : closure (Iio t) = Iic t := closure_Iio' (a := t) ⟨0, htpos⟩
      rw [hcl] at hsub
      exact hsub (self_mem_Iic)
    · rw [← htz, h0, norm_zero]; exact hR.le
  have key : ∀ u : unitInterval, u ≤ τ → raw b u = raw a u := by
    intro u hu
    rw [raw_of_good hga, raw_of_good hgb]
    rcases (u.2.2).lt_or_eq with hu1 | hu1
    · simp only [Stage.fromTime, if_pos hu1]
      rw [htr _ (hbound u hu hu1)]
    · have huone : u = 1 := Subtype.ext hu1
      have hτ1 : τ = 1 := le_antisymm (unitInterval.le_one τ) (huone ▸ hu)
      have hall : ∀ t : ℝ≥0, ‖a.η t‖ ≤ R := by
        intro t
        have hden : (0 : ℝ) < 1 + t := by have := t.2; linarith
        set x : ℝ := (t : ℝ) / (1 + t) with hx
        have hx1 : x < 1 := by rw [hx, div_lt_one hden]; linarith
        have hxI : x ∈ unitInterval := ⟨div_nonneg t.2 hden.le, hx1.le⟩
        have hxt : x / (1 - x) = (t : ℝ) := by
          have : 1 - x = 1 / (1 + t) := by rw [hx]; field_simp; ring
          rw [this, hx]; field_simp
        have := hbound ⟨x, hxI⟩ (hτ1 ▸ unitInterval.le_one _) hx1 t
        simp only [hxt, Real.toNNReal_coe] at this
        exact this le_rfl
      have hu1' : ¬ (u : ℝ) < 1 := by rw [hu1]; exact lt_irrefl _
      simp only [Stage.fromTime, if_neg hu1', Stage.endPoint]
      by_cases hl : a.life = ⊤
      · have hbl : b.life = ⊤ :=
          ENNReal.eq_top_of_forall_nnreal_le fun t =>
            (h t (hl ▸ le_top) fun v _ => hall v).1
        rw [if_pos hl, if_pos hbl]
      · set L := a.life.toNNReal with hL
        have hLe : (L : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hl
        obtain ⟨-, he, hlife⟩ := h L hLe.le (fun v _ => hall v)
        have hbl : b.life = a.life := hlife hLe
        rw [if_neg hl, if_neg (hbl ▸ hl), hbl, ← hL, he]
  have g1 : ∀ u : unitInterval, u < τ → raw b u ∉ farSet107 R := fun u hu => by
    rw [key u hu.le]; exact h1 u hu
  have g2 : raw b τ ∈ farSet107 R ∨ τ = 1 := by
    rw [key τ le_rfl]; exact h2
  change (Curve.ofRaw (raw a)).through (farSet107 R) =
    (Curve.ofRaw (raw b)).through (farSet107 R)
  rw [N6_1.through_ofRaw (raw a) h1 h2, N6_1.through_ofRaw (raw b) g1 g2]
  congr 1
  ext s
  exact (key _ (N6_1.tmul_le τ s)).symm

theorem ae_generated_stageLaw107 {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∀ᵐ a ∂stageLaw k w, a.generated :=
  (N8_2Arc.ae_gen_stageLaw hk hw).mono fun _ h => N4_6Gen.generated_of_mem h

/-- Remove the remote left marks one at a time, on a set which only reads the stage
within radius `R`. -/
theorem chain_set {k : ℝ} (hk : 0 < k) {V : Word} (hV : V.ready) {R d : ℝ} (hR : 0 < R)
    (hd : 1 ≤ d) {S : Set Stage} (hS : MeasurableSet S)
    (hinv : ∀ a b : Stage, a.generated → b.generated → Agr107 R a b → b ∈ S → a ∈ S)
    (L : List (ℝ × ℝ)) (hfar : ∀ p ∈ L, p.1 + d + 1 ≤ -(7 * R))
    (hL : L.Pairwise fun p q => q.1 ≤ p.1) (hVL : ∀ p ∈ L, ∀ q ∈ V.left, p.1 ≤ q.1) :
    (⟨V.left ++ L, V.right⟩ : Word).ready ∧
      stageLaw k ⟨V.left ++ L, V.right⟩ S ≤
        stageLaw k V S + (L.map fun p => N8_4.farCost k R d p.2).sum := by
  induction L using List.reverseRecOn with
  | nil =>
    have e : (⟨V.left ++ [], V.right⟩ : Word) = V := by simp
    rw [e]
    exact ⟨hV, by simp⟩
  | append_singleton L p ih =>
    have hp : p ∈ L ++ [p] := List.mem_append_right _ (List.mem_singleton_self p)
    obtain ⟨hw, hle⟩ := ih (fun q hq => hfar q (List.mem_append_left _ hq))
      (hL.sublist (List.sublist_append_left _ _))
      (fun q hq => hVL q (List.mem_append_left _ hq))
    set B : Word := ⟨V.left ++ L, V.right⟩ with hB
    have he : (⟨V.left ++ (L ++ [p]), V.right⟩ : Word) = N8_2Up.farLeft B p.1 p.2 := by
      simp [N8_2Up.farLeft, hB, List.append_assoc]
    have hp0 : p.1 < 0 := by
      have := hfar p hp
      linarith
    have hmin : ∀ q ∈ B.left, p.1 ≤ q.1 := by
      intro q hq
      rcases List.mem_append.1 hq with h | h
      · exact hVL p hp q h
      · exact (List.pairwise_append.1 hL).2.2 q h p (List.mem_singleton_self p)
    have hv : (N8_2Up.farLeft B p.1 p.2).ready := N8_2Up.ready_farLeft hw hmin hp0
    refine ⟨he ▸ hv, ?_⟩
    obtain ⟨J, hJ, hbad⟩ := N8_2AgreeMeas.exists_coupling_of_tiltData
      (N8_2FarTilt.tiltData_of_setup
        (N8_2FarSetup.farSetup hk hw hv hp0.le hd hR (hfar p hp)))
    have h2 : stageLaw k (N8_2Up.farLeft B p.1 p.2) S = J (Prod.snd ⁻¹' S) := by
      rw [← hJ.2, Measure.map_apply measurable_snd hS]
    have h1 : J (Prod.fst ⁻¹' S) = stageLaw k B S := by
      rw [← hJ.1, Measure.map_apply measurable_fst hS]
    have g1 : ∀ᵐ z ∂J, z.1.generated :=
      ae_of_ae_map measurable_fst.aemeasurable
        (hJ.1.symm ▸ ae_generated_stageLaw107 hk hw.1)
    have g2 : ∀ᵐ z ∂J, z.2.generated :=
      ae_of_ae_map measurable_snd.aemeasurable
        (hJ.2.symm ▸ ae_generated_stageLaw107 hk hv.1)
    have hsub : (Prod.snd ⁻¹' S : Set (Stage × Stage)) ≤ᵐ[J]
        (Prod.fst ⁻¹' S ∪ {z | ¬ N8_2Up.AgreeWithin B R z.1 z.2} : Set (Stage × Stage)) := by
      filter_upwards [g1, g2] with z hz1 hz2 hzS
      by_cases hA : N8_2Up.AgreeWithin B R z.1 z.2
      · refine Or.inl (hinv z.1 z.2 hz1 hz2 (fun t ht hu => ?_) hzS)
        obtain ⟨c1, c2, -, -, c3⟩ := hA t ht hu
        exact ⟨c1, c2, c3⟩
      · exact Or.inr hA
    rw [he, h2]
    calc J (Prod.snd ⁻¹' S)
        ≤ J (Prod.fst ⁻¹' S) + J {z | ¬ N8_2Up.AgreeWithin B R z.1 z.2} :=
          (measure_mono_ae hsub).trans (measure_union_le _ _)
      _ ≤ (stageLaw k V S + (L.map fun p => N8_4.farCost k R d p.2).sum) +
            N8_4.farCost k R d p.2 := add_le_add (h1 ▸ hle) hbad
      _ = _ := by simp [List.sum_append, add_assoc]

theorem Agr107.refl_stage {R : ℝ} {a b : Stage} (h : Agr107 R a b) :
    Agr107 R (N1_1.reflStage a) (N1_1.reflStage b) := by
  intro t ht hu
  obtain ⟨c1, c2, c3⟩ := h t ht fun u hut => by
    have := hu u hut
    change ‖InteractingSLE.LP.reflectC (a.η u)‖ ≤ R at this
    rwa [show ‖InteractingSLE.LP.reflectC (a.η u)‖ = ‖a.η u‖ by
      simp [InteractingSLE.LP.reflectC]] at this
  exact ⟨c1, congrArg InteractingSLE.LP.reflectC c2, c3⟩

/-- The same on both sides. -/
theorem chain_both {k : ℝ} (hk : 0 < k) {V : Word} (hV : V.ready) {R d : ℝ} (hR : 0 < R)
    (hd : 1 ≤ d) {S : Set Stage} (hS : MeasurableSet S)
    (hinv : ∀ a b : Stage, a.generated → b.generated → Agr107 R a b → b ∈ S → a ∈ S)
    (L M : List (ℝ × ℝ)) (hfar : ∀ p ∈ L, p.1 + d + 1 ≤ -(7 * R))
    (hL : L.Pairwise fun p q => q.1 ≤ p.1) (hVL : ∀ p ∈ L, ∀ q ∈ V.left, p.1 ≤ q.1)
    (gfar : ∀ p ∈ M, -p.1 + d + 1 ≤ -(7 * R))
    (hM : M.Pairwise fun p q => p.1 ≤ q.1) (hVM : ∀ p ∈ M, ∀ q ∈ V.right, q.1 ≤ p.1) :
    stageLaw k ⟨V.left ++ L, V.right ++ M⟩ S ≤
      stageLaw k V S + (L.map fun p => N8_4.farCost k R d p.2).sum +
        (M.map fun p => N8_4.farCost k R d p.2).sum := by
  obtain ⟨hw1, hle1⟩ := chain_set hk hV hR hd hS hinv L hfar hL hVL
  set V1 : Word := ⟨V.left ++ L, V.right⟩ with hV1
  set M' : List (ℝ × ℝ) := M.map fun p => (-p.1, p.2) with hM'
  set S' : Set Stage := N1_1.reflStage ⁻¹' S with hS'
  have hS'm : MeasurableSet S' := N1_1.measurable_reflStage hS
  have hinv' : ∀ a b : Stage, a.generated → b.generated → Agr107 R a b → b ∈ S' → a ∈ S' := by
    intro a b ha hb h hbS
    refine hinv _ _ ?_ ?_ h.refl_stage hbS
    · exact N1_1.generated_refl ha
    · exact N1_1.generated_refl hb
  have hfar' : ∀ p ∈ M', p.1 + d + 1 ≤ -(7 * R) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact gfar q hq
  have hpw' : M'.Pairwise fun p q => q.1 ≤ p.1 := by
    rw [hM', List.pairwise_map]
    exact hM.imp fun h => neg_le_neg h
  have hVM' : ∀ p ∈ M', ∀ q ∈ V1.swap.left, p.1 ≤ q.1 := by
    intro p hp q hq
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 (show q ∈ V.right.map (fun p => (-p.1, p.2)) from hq)
    exact neg_le_neg (hVM p0 hp0 q0 hq0)
  obtain ⟨hw2, hle2⟩ := chain_set hk (N5_4.swap_ready V1 hw1) hR hd hS'm hinv' M' hfar' hpw' hVM'
  have he : (⟨V1.swap.left ++ M', V1.swap.right⟩ : Word) =
      (⟨V.left ++ L, V.right ++ M⟩ : Word).swap := by
    simp [Word.swap, hV1, hM', List.map_append]
  have hsw : ∀ w : Word, w.ordered → stageLaw k w.swap S' = stageLaw k w S := by
    intro w hw
    rw [N8_2Mirror.stageLaw_swap hk hw, Measure.map_apply N1_1.measurable_reflStage hS'm]
    congr 1
    ext a
    simp [hS', N1_1.reflStage_reflStage]
  have hword : (⟨V.left ++ L, V.right ++ M⟩ : Word).ordered := by
    have h := N5_4.swap_ready _ (he ▸ hw2)
    have e2 : (⟨V.left ++ L, V.right ++ M⟩ : Word).swap.swap =
        ⟨V.left ++ L, V.right ++ M⟩ := by
      simp [Word.swap, List.map_map, Function.comp_def]
    exact (e2 ▸ h).1
  have hcost : (M'.map fun p => N8_4.farCost k R d p.2) =
      M.map fun p => N8_4.farCost k R d p.2 := by
    rw [hM', List.map_map]; rfl
  rw [he, hsw _ hword, hsw V1 hw1.1, hcost] at hle2
  exact hle2.trans (add_le_add hle1 le_rfl)

/-- The cost of one remote mark at radius `1` is linear in the small radius. -/
theorem farCost_le {k W c r d : ℝ} (hk : 0 < k) (hc : |c| ≤ W) (hr : 0 < r)
    (hr16 : r ≤ 1 / 16) (hd : 1 / (2 * r) ≤ d) :
    N8_4.farCost k 1 d c ≤ ENNReal.ofReal
      (W * √(10 / k * Real.exp (10 * W ^ 2 / (256 * k))) * r) := by
  have hW : 0 ≤ W := (abs_nonneg c).trans hc
  have hdpos : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hcd : |c / d| ≤ 2 * W * r := by
    rw [abs_div, abs_of_pos hdpos, div_le_iff₀ hdpos]
    have h1 : (1 : ℝ) ≤ d * (2 * r) := (div_le_iff₀ (by positivity)).1 hd
    calc |c| ≤ W * 1 := by rw [mul_one]; exact hc
      _ ≤ W * (d * (2 * r)) := mul_le_mul_of_nonneg_left h1 hW
      _ = 2 * W * r * d := by ring
  have hsq : (c / d) ^ 2 ≤ (2 * W * r) ^ 2 :=
    sq_le_sq' (neg_le_of_abs_le hcd) (le_of_abs_le hcd)
  set x : ℝ := (1 ^ 2 / 2 + 2) * (c / d) ^ 2 / k with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 10 * W ^ 2 / k * r ^ 2 := by
    have e : 10 * W ^ 2 / k * r ^ 2 = (1 ^ 2 / 2 + 2) * (2 * W * r) ^ 2 / k := by ring
    rw [hx, e]
    gcongr
  have hx2 : x ≤ 10 * W ^ 2 / (256 * k) := by
    refine hx1.trans ?_
    have hr2 : r ^ 2 ≤ 1 / 256 := by
      have := mul_le_mul hr16 hr16 hr.le (by norm_num)
      nlinarith
    have e : 10 * W ^ 2 / (256 * k) = 10 * W ^ 2 / k * (1 / 256) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hr2 (by positivity)
  have hexp : Real.exp x - 1 ≤ x * Real.exp x := by
    have h := Real.add_one_le_exp (-x)
    have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h'
    linarith
  have hfin : Real.exp x - 1 ≤
      (W * √(10 / k * Real.exp (10 * W ^ 2 / (256 * k))) * r) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    refine hexp.trans ?_
    have h := mul_le_mul hx1 (Real.exp_le_exp.2 hx2) (Real.exp_pos x).le (by positivity)
    refine h.trans_eq (by ring)
  unfold N8_4.farCost
  refine ENNReal.ofReal_le_ofReal ?_
  calc √(Real.exp x - 1)
      ≤ √((W * √(10 / k * Real.exp (10 * W ^ 2 / (256 * k))) * r) ^ 2) := Real.sqrt_le_sqrt hfin
    _ = _ := Real.sqrt_sq (by positivity)

theorem sum_farCost_le {k W r d : ℝ} (hk : 0 < k) (hr : 0 < r) (hr16 : r ≤ 1 / 16)
    (hd : 1 / (2 * r) ≤ d) (n : ℕ) (L : List (ℝ × ℝ)) (hn : L.length ≤ n)
    (hL : ∀ p ∈ L, |p.2| ≤ |W|) :
    (L.map fun p => N8_4.farCost k 1 d p.2).sum ≤ ENNReal.ofReal
      (n * (|W| * √(10 / k * Real.exp (10 * |W| ^ 2 / (256 * k))) * r)) := by
  set K := |W| * √(10 / k * Real.exp (10 * |W| ^ 2 / (256 * k))) * r with hK
  have hK0 : 0 ≤ K := by positivity
  have h : (L.map fun p => N8_4.farCost k 1 d p.2).sum ≤
      (L.map fun p => N8_4.farCost k 1 d p.2).length • ENNReal.ofReal K := by
    refine List.sum_le_length_nsmul _ _ fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact farCost_le hk (hL p hp) hr hr16 hd
  refine h.trans ?_
  rw [List.length_map, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ENNReal.ofReal_natCast]
  exact mul_le_mul' (Nat.cast_le.2 hn) le_rfl

/-- The far-mark comparison for a two-force base with both weights above `-2`. -/
theorem girs_two {k : ℝ} (hk : 0 < k) {a b : ℝ} (ha : -2 < a) (hb : -2 < b)
    (n : ℕ) (W : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Word, w.ready → FarExt n W (.two a b 0 0) w →
      ∀ R : ℝ, 0 < R → ∀ A : Set Curve, MeasurableSet A →
        chordal k w (stop107 R ⁻¹' A) ≤
          chordal k (.two a b 0 0) (stop107 R ⁻¹' A) + ENNReal.ofReal (C*R) := by
  set K := |W| * √(10 / k * Real.exp (10 * |W| ^ 2 / (256 * k))) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨16 + 2 * n * K, by positivity, fun w hw hext R hR A hA => ?_⟩
  have hC : 0 ≤ (16 + 2 * n * K) * R := by positivity
  rcases lt_or_ge (1 / 16 : ℝ) R with hbig | hsmall
  · have := StageLaw.isProbabilityMeasure_chordal hk hw.1
    refine prob_le_one.trans (le_trans ?_ (le_add_of_nonneg_left (zero_le)))
    rw [ENNReal.one_le_ofReal]
    have h0 : 0 ≤ 2 * n * K * R := by positivity
    nlinarith
  set w0 : Word := .two a b 0 0 with hw0
  have hw0l : w0.left = [(0, a)] := by simp [hw0, Word.two]
  have hw0r : w0.right = [(0, b)] := rfl
  have hw0a : w0 = Word.adjacent a b := by simp [hw0, Word.two, Word.adjacent]
  have hready0 : w0.ready := hw0a ▸ N37_3.adjacent_ready ha hb
  obtain ⟨L, M, hl, hr, hLn, hMn, hLf, hMf⟩ := hext
  set c : ℝ≥0 := (R⁻¹).toNNReal ^ 2 with hc
  have hc0 : c ≠ 0 := pow_ne_zero 2 (by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; exact inv_pos.2 hR)
  have hsc : √(c : ℝ) = R⁻¹ := by
    rw [hc, NNReal.coe_pow, Real.coe_toNNReal _ (inv_nonneg.2 hR.le),
      Real.sqrt_sq (inv_nonneg.2 hR.le)]
  set lam : ℝ := R⁻¹ with hlam
  have hlam0 : 0 < lam := inv_pos.2 hR
  have hlam16 : 16 ≤ lam := by
    have := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 1 / 16) hR).2 hsmall
    simpa [hlam] using this
  set S : Set Stage := {a | stop107 R (Curve.ofRaw (raw a)) ∈ A} with hS
  have hSm : MeasurableSet S := (measurable_stop107 R).comp measurable_path' hA
  have hlaw : ∀ v : Word, v.ready →
      chordal k v (stop107 R ⁻¹' A) = stageLaw k (N61_1.wdil lam v) (N61_1.sdil c ⁻¹' S) := by
    intro v hv
    have h1 : chordal k v (stop107 R ⁻¹' A) = stageLaw k v S := by
      unfold chordal
      rw [Measure.map_apply_of_aemeasurable (aemeasurable_path hk hv.1)
        (measurable_stop107 R hA)]
      refine measure_congr ?_
      filter_upwards [ae_generated_stageLaw107 hk hv.1] with x hx
      change (stop107 R x.path ∈ A) = (stop107 R (Curve.ofRaw (raw x)) ∈ A)
      rw [path_eq_raw (good_of_generated hx)]
    have h2 := N8_1StageAlign.map_sdil_stageLaw hk
      (N8_1StageAlign.wdil_ready hlam0 hv).1 hc0
    have e : N61_1.wdil (√(c : ℝ))⁻¹ (N61_1.wdil lam v) = v := by
      rw [hsc]
      have hR0 : R ≠ 0 := hR.ne'
      simp [N61_1.wdil, hlam, List.map_map, Function.comp_def, ← mul_assoc, hR0]
    rw [e] at h2
    rw [h1, ← h2, Measure.map_apply (N61_1.measurable_sdil hc0) hSm]
  have hS'm : MeasurableSet (N61_1.sdil c ⁻¹' S) := N61_1.measurable_sdil hc0 hSm
  have hinv : ∀ x y : Stage, x.generated → y.generated → Agr107 1 x y →
      y ∈ N61_1.sdil c ⁻¹' S → x ∈ N61_1.sdil c ⁻¹' S := by
    intro x y hx hy h hyS
    have hA' : Agr107 R (N61_1.sdil c x) (N61_1.sdil c y) := by
      intro t ht hu
      have hcpos : 0 < c := pos_iff_ne_zero.2 hc0
      have hcc : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hc0
      have hη : ∀ (z : Stage) (s : ℝ≥0),
          (N61_1.sdil c z).η s = ((R : ℝ) : ℂ) * z.η (c * s) := by
        intro z s
        change (((√(c : ℝ))⁻¹ : ℝ) : ℂ) * z.η (c * s) = _
        rw [hsc, hlam, inv_inv]
      have hle : ∀ (z : Stage) (s : ℝ≥0),
          (s : ℝ≥0∞) ≤ (N61_1.sdil c z).life ↔ ((c * s : ℝ≥0) : ℝ≥0∞) ≤ z.life := by
        intro z s
        change (s : ℝ≥0∞) ≤ z.life / c ↔ _
        rw [ENNReal.le_div_iff_mul_le (Or.inl hcc) (Or.inl ENNReal.coe_ne_top),
          ENNReal.coe_mul, mul_comm]
      obtain ⟨c1, c2, c3⟩ := h (c * t) ((hle x t).1 ht) (fun v hv => by
        have hvt : v / c ≤ t := by
          rw [div_le_iff₀ hcpos, mul_comm]; exact hv
        have := hu (v / c) hvt
        rw [hη, mul_div_cancel₀ v hc0, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hR.le] at this
        exact le_of_mul_le_mul_left (by rwa [mul_one]) hR)
      refine ⟨(hle y t).2 c1, by rw [hη, hη, c2], fun heq => ?_⟩
      have hct : ((c * t : ℝ≥0) : ℝ≥0∞) = x.life := by
        change (t : ℝ≥0∞) = x.life / c at heq
        rw [ENNReal.coe_mul, heq, ENNReal.mul_div_cancel hcc ENNReal.coe_ne_top]
      change y.life / c = x.life / c
      rw [c3 hct]
    have e := stop107_eq_of_agr hR (N61_1.generated_sdil hc0 hx)
      (N61_1.generated_sdil hc0 hy) hA'
    change stop107 R (Curve.ofRaw (raw (N61_1.sdil c x))) ∈ A
    rw [e]
    exact hyS
  have hord := hw.1
  set d : ℝ := lam - 8 with hd
  have hd1 : 1 ≤ d := by rw [hd]; linarith
  have hd2 : 1 / (2 * R) ≤ d := by
    have : 1 / (2 * R) = lam / 2 := by rw [hlam]; field_simp
    rw [this, hd]; linarith
  set L' : List (ℝ × ℝ) := L.map fun p => (lam * p.1, p.2) with hL'
  set M' : List (ℝ × ℝ) := M.map fun p => (lam * p.1, p.2) with hM'
  have hV0 : N61_1.wdil lam w0 = w0 := by
    simp [N61_1.wdil, hw0, Word.two]
  have hVw : N61_1.wdil lam w = ⟨w0.left ++ L', w0.right ++ M'⟩ := by
    have e : N61_1.wdil lam w =
        ⟨(N61_1.wdil lam w0).left ++ L', (N61_1.wdil lam w0).right ++ M'⟩ := by
      simp only [N61_1.wdil, hl, hr, List.map_append, hL', hM']
    rw [e, hV0]
  have hfar : ∀ p ∈ L', p.1 + d + 1 ≤ -(7 * 1) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have h := mul_le_mul_of_nonneg_left (hLf q hq).1 hlam0.le
    change lam * q.1 + d + 1 ≤ -(7 * 1)
    rw [hd]; linarith
  have gfar : ∀ p ∈ M', -p.1 + d + 1 ≤ -(7 * 1) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have h := mul_le_mul_of_nonneg_left (hMf q hq).1 hlam0.le
    change -(lam * q.1) + d + 1 ≤ -(7 * 1)
    rw [hd]; linarith
  have hpwL : L.Pairwise fun p q => q.1 ≤ p.1 := by
    have h := hord.1
    have hp : w.left.Pairwise fun p q => q.1 ≤ p.1 := by
      rw [List.pairwise_iff_get]
      intro i j hij
      exact h hij.le
    rw [hl] at hp
    exact (List.pairwise_append.1 hp).2.1
  have hpwM : M.Pairwise fun p q => p.1 ≤ q.1 := by
    have h := hord.2.2.1
    have hp : w.right.Pairwise fun p q => p.1 ≤ q.1 := by
      rw [List.pairwise_iff_get]
      intro i j hij
      exact h hij.le
    rw [hr] at hp
    exact (List.pairwise_append.1 hp).2.1
  have hpL : L'.Pairwise fun p q => q.1 ≤ p.1 := by
    rw [hL', List.pairwise_map]
    exact hpwL.imp fun h => mul_le_mul_of_nonneg_left h hlam0.le
  have hpM : M'.Pairwise fun p q => p.1 ≤ q.1 := by
    rw [hM', List.pairwise_map]
    exact hpwM.imp fun h => mul_le_mul_of_nonneg_left h hlam0.le
  have hVL : ∀ p ∈ L', ∀ q ∈ w0.left, p.1 ≤ q.1 := by
    intro p hp q hq
    rw [hw0l, List.mem_singleton] at hq
    have := hfar p hp
    rw [hq]; change p.1 ≤ 0; linarith
  have hVM : ∀ p ∈ M', ∀ q ∈ w0.right, q.1 ≤ p.1 := by
    intro p hp q hq
    rw [hw0r, List.mem_singleton] at hq
    have := gfar p hp
    rw [hq]; change 0 ≤ p.1; linarith
  have hmain := chain_both hk hready0 one_pos hd1 hS'm hinv L' M' hfar hpL hVL gfar hpM hVM
  rw [hlaw w hw, hlaw w0 hready0, hVw, hV0]
  refine hmain.trans ?_
  have hsum : ∀ N : Marks, N.length ≤ n → (∀ p ∈ N, |p.2| ≤ W) →
      ((N.map fun p => (lam * p.1, p.2)).map fun p => N8_4.farCost k 1 d p.2).sum ≤
        ENNReal.ofReal (n * (K * R)) := by
    intro N hN hNW
    refine sum_farCost_le hk hR hsmall hd2 n _ (by simpa using hN) fun p hp => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (hNW q hq).trans (le_abs_self W)
  rw [add_assoc]
  refine add_le_add le_rfl ((add_le_add (hsum L hLn fun p hp => (hLf p hp).2)
    (hsum M hMn fun p hp => (hMf p hp).2)).trans ?_)
  have h0 : 0 ≤ (n : ℝ) * (K * R) := by positivity
  rw [← ENNReal.ofReal_add h0 h0]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith

/-- The form used by the outward step. -/
theorem girs107 (k : ℝ) (hk : ordinary k) (s : Side) (e : End) (u : Wall) (hu : u.valid)
    (n : ℕ) (W : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Word, w.ready → FarExt n W (base107 k s e u) w →
      0 < e.displacement u → ∀ R : ℝ, 0 < R → ∀ A : Set Curve, MeasurableSet A →
        chordal k w (stop107 R ⁻¹' A) ≤
          chordal k (base107 k s e u) (stop107 R ⁻¹' A) + ENNReal.ofReal (C*R) := by
  have havoid : -2 < avoid k := by unfold avoid; linarith [hk.1]
  by_cases hd : 0 < e.displacement u
  swap
  · exact ⟨1, one_pos, fun w _ _ h => absurd h hd⟩
  have hb : -2 < -2 + |e.displacement u| := by
    have := abs_pos.2 hd.ne'
    linarith
  set s' : Side := if e = .top then s.opp else s with hs'
  have h1 : -2 < s'.select (-2 + |e.displacement u|) (avoid k) := by
    cases s' <;> first | exact hb | exact havoid
  have h2 : -2 < s'.select (avoid k) (-2 + |e.displacement u|) := by
    cases s' <;> first | exact hb | exact havoid
  obtain ⟨C, hC, H⟩ := girs_two hk.1 h1 h2 n W
  exact ⟨C, hC, fun w hw hext _ R hR A hA => H w hw hext R hR A hA⟩

end IGBlueprint.Lib.N10_7
