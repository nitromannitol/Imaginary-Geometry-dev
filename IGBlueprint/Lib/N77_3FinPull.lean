import IGBlueprint.Lib.N77_3FinTurn
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N51_1FinTreDet
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.N37_4FinPsC
import IGBlueprint.Lib.N11_1RepRec
import IGBlueprint.Lib.N43_4FinSbp

/-!
# Node 77.3: a prefix stop read through a map

`pull F T`: the first time at which the image under `F` of the path meets the stop `T`. It is a prefix stop, and the image of
the path up to this time is the path of `T`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N11_1FinFin (upTo upTo_one upTo_clock clock_exists prefix_iff map_path map_upTo)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

local notation "𝕀" => Icc (0 : ℝ) 1

/-- A change of clock. -/
theorem repar {G : ℝ → Sph} {θ : ℝ → ℝ} (hG : ContinuousOn G 𝕀) (h0 : θ 0 = 0) (h1 : θ 1 = 1) (hm : MonotoneOn θ 𝕀)
    (hc : ContinuousOn θ 𝕀) : Curve.ofFun (fun s => G (θ s)) = Curve.ofFun G := by
  rw [← upTo_one, ← upTo_one G]
  exact upTo_clock zero_le_one h0 h1 hm hc hG fun x _ => rfl

theorem map_run {c : Curve} {F : SphereMap} (hF : ContinuousOn F c.trace) : c.map F = Curve.ofFun (F ∘ c.run) := by
  conv_lhs => rw [← N42_1Fin.ofFun_run c]
  exact map_path (N1_2.continuousOn_run c) hF

/-- The reversal of an image. -/
theorem map_rev {c : Curve} {F : SphereMap} (hF : ContinuousOn F c.trace) : (c.map F).rev = c.rev.map F := by
  have hc := N1_2.continuousOn_run c
  have hFc : ContinuousOn (F ∘ c.run) 𝕀 := hF.comp hc (mapsTo_image _ _)
  obtain ⟨φ, h1, h2, h3, h4, h5, -, h6⟩ := clock_exists hFc
  rw [← map_run hF] at h6
  have hflip : MapsTo (fun s : ℝ => 1 + (0 - 1) * s) 𝕀 𝕀 := fun s hs => by constructor <;> simp only <;> linarith [hs.1, hs.2]
  have hC := N1_2.continuousOn_run (c.map F)
  have e1 : c.rev.map F = Curve.ofFun fun s => F (c.run (1 + (0 - 1) * s)) :=
    map_path (F := fun s => c.run (1 + (0 - 1) * s)) (hc.comp (by fun_prop) hflip)
      (hF.mono (by rintro _ ⟨s, hs, rfl⟩; exact ⟨_, hflip hs, rfl⟩))
  rw [e1]
  symm
  have e2 := repar (G := fun s => (c.map F).run (1 + (0 - 1) * s)) (θ := fun s => 1 - φ (1 - s)) (hC.comp (by fun_prop) hflip)
    (by simp [h5]) (by simp [h4]) (fun s hs t ht hst => by
      have := h1 (show 1 - t ∈ 𝕀 from ⟨by linarith [ht.2], by linarith [ht.1]⟩)
        (show 1 - s ∈ 𝕀 from ⟨by linarith [hs.2], by linarith [hs.1]⟩) (by linarith)
      simp only
      linarith) (continuousOn_const.sub (h2.comp (by fun_prop) fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩))
  refine Eq.trans (N5_2.ofFun_congr fun s hs => ?_) e2
  have h7 := h6 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  show F (c.run (1 + (0 - 1) * s)) = _
  rw [show (1 : ℝ) + (0 - 1) * s = 1 - s by ring]
  rw [show (1 : ℝ) + (0 - 1) * (1 - φ (1 - s)) = φ (1 - s) by ring, h7]
  rfl

/-- The image of the two parts of a path. -/
theorem map_split {c : Curve} {F : SphereMap} (hF : ContinuousOn F c.trace) {x : ℝ} (hx : x ∈ 𝕀) :
    ∃ y ∈ 𝕀, (c.part 0 x).map F = (c.map F).part 0 y ∧ (c.part x 1).map F = (c.map F).part y 1 := by
  have key : ∀ {d : Curve}, ContinuousOn F d.trace → ∀ {x : ℝ}, x ∈ 𝕀 → ∃ φ : ℝ → ℝ, MapsTo φ 𝕀 𝕀 ∧
      (d.part 0 x).map F = (d.map F).part 0 (φ x) ∧ (d.part x 1).map F = (d.map F).part (φ x) 1 := by
    intro c hF x hx
    have hc := N1_2.continuousOn_run c
    have hFc : ContinuousOn (F ∘ c.run) 𝕀 := hF.comp hc (mapsTo_image _ _)
    obtain ⟨φ, h1, h2, h3, h4, h5, -, h6⟩ := clock_exists hFc
    rw [← map_run hF] at h6
    have hC := N1_2.continuousOn_run (c.map F)
    -- the general piece
    have gen : ∀ a b : ℝ, a ∈ 𝕀 → b ∈ 𝕀 → a ≤ b → (c.part a b).map F = (c.map F).part (φ a) (φ b) := by
      intro a b ha hb hab
      have m1 : MapsTo (fun s : ℝ => a + (b - a) * s) 𝕀 𝕀 := fun s hs => by
        constructor <;> simp only <;> nlinarith [hs.1, hs.2, ha.1, ha.2, hb.1, hb.2]
      have hφ : φ a ≤ φ b := h1 ha hb hab
      have m2 : MapsTo (fun s : ℝ => φ a + (φ b - φ a) * s) 𝕀 𝕀 := fun s hs => by
        have := h3 ha; have := h3 hb
        constructor <;> simp only <;> nlinarith [hs.1, hs.2, (h3 ha).1, (h3 ha).2, (h3 hb).1, (h3 hb).2]
      have e1 : (c.part a b).map F = Curve.ofFun fun s => F (c.run (a + (b - a) * s)) :=
        map_path (F := fun s => c.run (a + (b - a) * s)) (hc.comp (by fun_prop) m1)
          (hF.mono (by rintro _ ⟨s, hs, rfl⟩; exact ⟨_, m1 hs, rfl⟩))
      rw [e1]
      rcases hφ.eq_or_lt with he | hlt
      · refine N5_2.ofFun_congr fun s hs => ?_
        have h7 := h6 _ (m1 hs)
        have h8 : φ (a + (b - a) * s) = φ a := le_antisymm
          ((h1 (m1 hs) hb (by nlinarith [hs.1, hs.2])).trans he.ge) (h1 ha (m1 hs) (by nlinarith [hs.1, hs.2]))
        rw [h8] at h7
        rw [← he, sub_self, zero_mul, add_zero, h7]
        rfl
      · have hd : 0 < φ b - φ a := sub_pos.2 hlt
        have e2 := repar (G := fun s => (c.map F).run (φ a + (φ b - φ a) * s))
          (θ := fun s => (φ (a + (b - a) * s) - φ a) / (φ b - φ a)) (hC.comp (by fun_prop) m2)
          (by simp) (by
            simp only [mul_one, add_sub_cancel]
            exact div_self hd.ne') (fun s hs t ht hst => by
            have := h1 (m1 hs) (m1 ht) (by nlinarith)
            simp only
            gcongr) (((h2.comp (by fun_prop) m1).sub continuousOn_const).div_const _)
        refine Eq.trans (N5_2.ofFun_congr fun s hs => ?_) e2
        have h7 := h6 _ (m1 hs)
        rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel, h7]
        rfl
    refine ⟨φ, h3, ?_, ?_⟩
    · rw [gen 0 x ⟨le_rfl, zero_le_one⟩ hx hx.1, h4]
    · rw [gen x 1 hx ⟨zero_le_one, le_rfl⟩ hx.2, h5]
  obtain ⟨φ, h1, h2, h3⟩ := key hF hx
  exact ⟨φ x, h1 hx, h2, h3⟩

/-- Every prefix of an image is the image of a prefix. -/
theorem prefix_up {c : Curve} {F : SphereMap} (hF : ContinuousOn F c.trace) {p : Curve} (h : p.Prefix (c.map F)) :
    ∃ x ∈ 𝕀, (c.part 0 x).map F = p := by
  have hc := N1_2.continuousOn_run c
  rw [map_run hF] at h
  obtain ⟨x, hx, rfl⟩ := (prefix_iff (hF.comp hc (mapsTo_image _ _))).1 h
  refine ⟨x, hx, ?_⟩
  have h1 : Icc 0 x ⊆ 𝕀 := Icc_subset_Icc_right hx.2
  have h2 := map_upTo hx.1 (hc.mono h1) (g := F) (hF.mono (image_mono h1))
  rw [← h2]
  congr 1
  exact N5_2.ofFun_congr fun s _ => by simp

theorem prefix_anti {a b : Curve} (h : a.Prefix b) (h' : b.Prefix a) : a = b := by
  rcases (N1_1.Lc_nonneg a).lt_or_eq with h0 | h0
  · exact N51_1Fin.Tre.prefix_antisymm h0 h h'
  · obtain ⟨t, ht, rfl⟩ := h'
    conv_lhs => rw [← N42_1Fin.ofFun_run a]
    exact N5_2.ofFun_congr fun s _ => N10_9Fin.run_const h0.symm _ _

/-- `p` is the least prefix of `y` in `G`. -/
def Least (G : Set Curve) (y p : Curve) : Prop := p.Prefix y ∧ p ∈ G ∧ ∀ p' : Curve, p'.Prefix y → p' ∈ G → p.Prefix p'

theorem Least.eq {G : Set Curve} {y p p' : Curve} (h : Least G y p) (h' : Least G y p') : p = p' :=
  prefix_anti (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)

theorem Least.move {G : Set Curve} {y p d : Curve} (h : Least G y p) (hd : p.Prefix d) : Least G d p := by
  refine ⟨hd, h.2.1, fun p' h1 h2 => ?_⟩
  obtain ⟨a, ha, ea⟩ := id hd
  obtain ⟨b, hb, eb⟩ := id h1
  rcases le_total a b with hab | hab
  · rw [← ea, ← eb]; exact StrongMarkov.prefix_part ha hb hab
  · refine h.2.2 _ (StrongMarkov.prefix_trans ?_ h.1) h2
    rw [← ea, ← eb]; exact StrongMarkov.prefix_part hb ha hab

/-- The first time. -/
def pullT (F : SphereMap) (T : PrefixStop) (y : Curve) : ℝ := sInf {x | x ∈ 𝕀 ∧ (y.part 0 x).map F ∈ T.hits}

/-- **The stop read through a map.** -/
def pull (F : SphereMap) (T : PrefixStop) : PrefixStop := ⟨{y | y.map F ∈ T.hits}, fun y => y.part 0 (pullT F T y)⟩

theorem cont_cut (y : Curve) : Continuous fun x : ℝ => y.part 0 x := by
  have e : (fun x : ℝ => y.part 0 x) = fun x => Curve.ofRaw (N37_3.cutRaw (y.rep, x)) := funext fun x => N1_1.part_eq_cutRaw y x
  rw [e]
  exact CurveBorel.continuous_ofRaw.comp (N37_3.continuous_cutRaw.comp (by fun_prop))

variable {F : SphereMap} {T : PrefixStop}

theorem pull_spec (hF : Continuous F) (hT : T.Valid) {y : Curve} (hy : y.map F ∈ T.hits) :
    pullT F T y ∈ 𝕀 ∧ (y.part 0 (pullT F T y)).map F = T.cut (y.map F) ∧
      ∀ x ∈ 𝕀, (y.part 0 x).map F ∈ T.hits → pullT F T y ≤ x := by
  set H := {x | x ∈ 𝕀 ∧ (y.part 0 x).map F ∈ T.hits} with hH
  obtain ⟨h1, h2⟩ := hT.2.2 _ hy
  obtain ⟨x₁, hx₁, e₁⟩ := prefix_up (hF.continuousOn) h1
  have hhit : T.cut (y.map F) ∈ T.hits := (h2 _ (N37_4Fin.prefix_refl _)).1
  have hx₁H : x₁ ∈ H := ⟨hx₁, by rw [e₁]; exact hhit⟩
  have hbd : BddBelow H := ⟨0, fun x hx => hx.1.1⟩
  have hlow : ∀ x ∈ H, x ≤ x₁ → (y.part 0 x).map F = T.cut (y.map F) := by
    intro x hx hxx
    have h3 : ((y.part 0 x).map F).Prefix (y.map F) := N11_1Rep.prefix_map ⟨x, hx.1, rfl⟩ hF.continuousOn
    obtain ⟨h4, h5⟩ := hT.2.2 _ hx.2
    have h6 := (h5 _ (StrongMarkov.prefix_trans h4 h3)).2
    refine prefix_anti ?_ (h6 ▸ h4)
    rw [← e₁]
    exact N11_1Rep.prefix_map (StrongMarkov.prefix_part hx.1 hx₁ hxx) hF.continuousOn
  have hcl : IsClosed {x : ℝ | (y.part 0 x).map F = T.cut (y.map F)} :=
    isClosed_singleton.preimage ((N17_2Chart.continuous_mapCurve hF).comp (cont_cut y))
  have h7 : sInf H ∈ closure (H ∩ Iic x₁) := by
    have h8 : sInf H = sInf (H ∩ Iic x₁) := by
      refine le_antisymm (csInf_le_csInf hbd ⟨x₁, hx₁H, mem_Iic.2 le_rfl⟩ inter_subset_left) (le_csInf ⟨x₁, hx₁H⟩ fun x hx => ?_)
      rcases le_total x x₁ with h | h
      · exact csInf_le (hbd.mono inter_subset_left) ⟨hx, h⟩
      · exact (csInf_le (hbd.mono inter_subset_left) ⟨hx₁H, mem_Iic.2 le_rfl⟩).trans h
    rw [h8]
    exact csInf_mem_closure ⟨x₁, hx₁H, mem_Iic.2 le_rfl⟩ (hbd.mono inter_subset_left)
  refine ⟨⟨le_csInf ⟨x₁, hx₁H⟩ fun x hx => hx.1.1, (csInf_le hbd hx₁H).trans hx₁.2⟩, ?_, fun x hx h => csInf_le hbd ⟨hx, h⟩⟩
  exact (closure_minimal (fun x hx => hlow x hx.1 hx.2) hcl) h7

theorem pull_least (hF : Continuous F) (hT : T.Valid) {y : Curve} (hy : y ∈ (pull F T).hits) :
    Least (pull F T).hits y ((pull F T).cut y) := by
  obtain ⟨h1, h2, h3⟩ := pull_spec hF hT hy
  refine ⟨⟨_, h1, rfl⟩, ?_, ?_⟩
  · show (y.part 0 (pullT F T y)).map F ∈ T.hits
    rw [h2]
    exact ((hT.2.2 _ hy).2 _ (N37_4Fin.prefix_refl _)).1
  · rintro _ ⟨x, hx, rfl⟩ h
    exact StrongMarkov.prefix_part h1 hx (h3 x hx h)

theorem measurable_pullT (hF : Continuous F) (hT : T.Valid) : Measurable (pullT F T) := by
  have hm : ∀ q : ℝ, MeasurableSet {y : Curve | (y.part 0 q).map F ∈ T.hits} := fun q =>
    ((N17_2Chart.continuous_mapCurve hF).measurable.comp (N43_4Fin.measurable_partAt 0 q)) hT.1
  refine measurable_of_Iio fun r => ?_
  have e : pullT F T ⁻¹' Iio r = ({y | y.map F ∈ T.hits} ∩ ({y | y ∈ {y : Curve | (y.part 0 1).map F ∈ T.hits} ∧ 1 < r} ∪
      ⋃ q : ℚ, {y | y ∈ {y : Curve | (y.part 0 q).map F ∈ T.hits} ∧ (q : ℝ) ∈ 𝕀 ∧ (q : ℝ) < r})) ∪
      ({y | y.map F ∈ T.hits}ᶜ ∩ {_y | 0 < r}) := by
    ext y
    by_cases hy : y.map F ∈ T.hits
    · obtain ⟨h1, h2, h3⟩ := pull_spec hF hT hy
      have hh : (y.part 0 (pullT F T y)).map F ∈ T.hits := by
        rw [h2]; exact ((hT.2.2 _ hy).2 _ (N37_4Fin.prefix_refl _)).1
      constructor
      · intro h
        have h' : pullT F T y < r := h
        refine .inl ⟨hy, ?_⟩
        rcases h1.2.eq_or_lt with h4 | h4
        · exact .inl ⟨by show (y.part 0 1).map F ∈ T.hits; rw [N1_1.part_zero_one]; exact hy, h4 ▸ h'⟩
        · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min h' h4)
          have hq : (q : ℝ) ∈ 𝕀 := ⟨h1.1.trans hq1.le, (hq2.trans_le (min_le_right _ _)).le⟩
          refine .inr (mem_iUnion.2 ⟨q, ?_, hq, hq2.trans_le (min_le_left _ _)⟩)
          have h5 := N11_1Rep.prefix_map (StrongMarkov.prefix_part (c := y) h1 hq hq1.le) (f := F) hF.continuousOn
          have h6 := hT.2.2 _ hh
          exact (h6.2 _ (StrongMarkov.prefix_trans h6.1 h5)).1
      · rintro (⟨-, h | h⟩ | ⟨h, -⟩)
        · exact lt_of_le_of_lt h1.2 h.2
        · obtain ⟨q, h4, h5, h6⟩ := mem_iUnion.1 h
          exact lt_of_le_of_lt (h3 q h5 h4) h6
        · exact absurd hy h
    · have h0 : pullT F T y = 0 := by
        have : {x | x ∈ 𝕀 ∧ (y.part 0 x).map F ∈ T.hits} = ∅ := by
          refine eq_empty_of_forall_notMem fun x hx => hy ?_
          have h5 : ((y.part 0 x).map F).Prefix (y.map F) := N11_1Rep.prefix_map ⟨x, hx.1, rfl⟩ hF.continuousOn
          have h6 := hT.2.2 _ hx.2
          exact (h6.2 _ (StrongMarkov.prefix_trans h6.1 h5)).1
        unfold pullT
        rw [this, Real.sInf_empty]
      constructor
      · intro h
        exact .inr ⟨hy, by show 0 < r; rw [← h0]; exact h⟩
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd h hy
        · show pullT F T y < r
          rw [h0]; exact h
  rw [e]
  have h0 : MeasurableSet {y : Curve | y.map F ∈ T.hits} := (N17_2Chart.continuous_mapCurve hF).measurable hT.1
  refine (h0.inter (((hm 1).inter (.const _)).union (MeasurableSet.iUnion fun q : ℚ => (hm q).inter (.const _)))).union
    (h0.compl.inter (.const _))

/-- **It is a prefix stop.** -/
theorem pull_valid (hF : Continuous F) (hT : T.Valid) : (pull F T).Valid := by
  refine ⟨(N17_2Chart.continuous_mapCurve hF).measurable hT.1, N1_1.measurable_part_of (measurable_pullT hF hT), fun y hy => ?_⟩
  have h1 := pull_least hF hT hy
  refine ⟨h1.1, fun d hd => ?_⟩
  have h2 : d ∈ (pull F T).hits := by
    have h3 := N11_1Rep.prefix_map hd (f := F) hF.continuousOn
    have h4 := hT.2.2 _ (show ((pull F T).cut y).map F ∈ T.hits from h1.2.1)
    exact (h4.2 _ (StrongMarkov.prefix_trans h4.1 h3)).1
  exact ⟨h2, (pull_least hF hT h2).eq (h1.move hd)⟩

/-- The image of the path up to the stop. -/
theorem pull_cut (hF : Continuous F) (hT : T.Valid) {y : Curve} (hy : y ∈ (pull F T).hits) :
    ((pull F T).cut y).map F = T.cut (y.map F) := (pull_spec hF hT hy).2.1

/-- The image of the rest. -/
theorem pull_tail (hF : Continuous F) (hT : T.Valid) {y : Curve} (hy : y ∈ (pull F T).hits) (hs : y.Simple)
    (hs' : (y.map F).Simple) : ((pull F T).tail y).map F = T.tail (y.map F) := by
  obtain ⟨h1, h2, -⟩ := pull_spec hF hT hy
  obtain ⟨x, hx, e1, e2⟩ := map_split (c := y) (F := F) hF.continuousOn h1
  show (y.after (y.part 0 (pullT F T y))).map F = (y.map F).after (T.cut (y.map F))
  rw [N10_7Fin.after_part hs h1, ← h2, e1, N10_7Fin.after_part hs' hx, e2]

end IGBlueprint.Lib.N77_3Fin.Sup
