import IGBlueprint.Lib.N10_9FinCh
import IGBlueprint.Lib.N9_4FinBtw

/-!
# Node 10.9: the redrawn middle between two shields

`mid_bad`, `mid_ret`: given two shields that are apart near the prescribed sites, and level crosscuts between them, the
redrawn middle is bad at all sites with probability at most `θ ^ n`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N9_4Fin (GP rd Btw rd_form)
open IGBlueprint.Lib.N9_3Fin (avoid_low)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-! ### Patterns of curves are Borel events -/

theorem isOpen_occ {O : Set Tr} (hO : IsOpen O) : IsOpen {p : C(I, Sph) | Occ p O} := by
  have e : {p : C(I, Sph) | Occ p O} = ⋃ q : {q : I × I × I // q.1 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2},
      {p | (p q.1.1, p q.1.2.1, p q.1.2.2) ∈ O} := by
    ext p
    rw [mem_iUnion]
    constructor
    · rintro ⟨s, u, t, h1, h2, h3⟩; exact ⟨⟨(s, u, t), h1, h2⟩, h3⟩
    · rintro ⟨⟨⟨s, u, t⟩, h1, h2⟩, h3⟩; exact ⟨s, u, t, h1, h2, h3⟩
  rw [e]
  refine isOpen_iUnion fun q => hO.preimage ?_
  fun_prop

theorem measurableSet_occ_rep {O : Set Tr} (hO : IsOpen O) : MeasurableSet {c : Curve | Occ c.rep O} :=
  (isOpen_occ hO).measurableSet.preimage CurveRepMeasurable.measurable_rep

theorem occ_zm {h : ℝ} {c : Curve} {O : Set Tr} : Occ (zm h c) O ↔ Occ c.rep (sh h O) := Iff.rfl

theorem sh_rt (h ℓ g : ℝ) : sh h (Rt ℓ g) = Rt (h + ℓ) g := by
  ext x
  refine and_congr ?_ ?_
  · show high (ℓ + g) (dl h x.1) ↔ _
    rw [high_dl, add_assoc]
  · show low (ℓ - g) (dl h x.2.2) ↔ _
    rw [low_dl, add_sub_assoc]

theorem not_ends {h B : ℝ} {q : Sph} (hq : dl h q ∈ Wd B) : q ≠ pt 0 ∧ q ≠ pole := by
  constructor
  · rintro rfl
    rw [dl_zero] at hq
    rcases hq.1 with h1 | h1
    · exact OnePoint.coe_ne_infty _ h1
    · exact h1.1 rfl
  · rintro rfl
    rcases hq.2 with h1 | h1
    · exact OnePoint.coe_ne_infty _ h1.symm
    · exact h1.1 rfl

/-! ### The region between the shields -/

/-- The traces of the two shields. -/
def Zt (Z : Shields) (s : Side) : Set Sph := (s.select Z.1 Z.2).trace

theorem scn_btw {M : Curve} {Z : Shields} (hZ : (M, Z) ∈ GP) {f : SphereMap} (hf : Btw Z.1 Z.2 f) (h B : ℝ) :
    Scn f (Zt Z) h B := by
  have hc : ∀ s : Side, halfChord (s.select Z.1 Z.2) := by
    rintro (_ | _)
    · exact hZ.1.2.chord
    · exact hZ.2.2.chord
  have hb : ∀ s : Side, bank f s = (s.select Z.1 Z.2).openTrace := by
    rintro (_ | _)
    · exact hf.left
    · exact hf.right
  refine ⟨hf.emb.cht.zp, fun s => (hc s).2.2, fun s q hq => ?_⟩
  obtain ⟨n0, n1⟩ := not_ends hq
  rw [closure_ray]
  constructor
  · rintro ⟨p, hp | hp | hp, rfl⟩
    · exact absurd (by rw [hp]; exact hf.zero) n0
    · exact absurd (by rw [hp]; exact hf.emb.inf) n1
    · have h1 : f p ∈ bank f s := ⟨p, hp, rfl⟩
      rw [hb s] at h1
      exact image_mono Ioo_subset_Icc_self h1
  · intro h1
    rcases N9_3Fin.trace_split _ h1 with h2 | h2 | h2
    · rw [← hb s] at h2
      obtain ⟨p, hp, rfl⟩ := h2
      exact ⟨p, Or.inr (Or.inr hp), rfl⟩
    · exact absurd (h2.trans (hc s).1) n0
    · exact absurd (h2.trans (hc s).2.1) n1

variable {k : ℝ}

theorem two_protects (l r : ℝ) {s : Side} (h : avoid k ≤ s.select l r) : (Word.two l r 0 0).protects k s := fun z hz => by
  rw [N10_8Fin.cum_two]
  have e : |s.select (-(0 : ℝ)) 0| ≤ z := by cases s <;> simpa [Side.select] using hz
  rw [ite_eq_left e]
  exact h

/-- An event of patterns of the redrawn path is an event of the chord. -/
theorem rd_le (hk : ordinary k) {M : Curve} {Z : Shields} (hZ : (M, Z) ∈ GP) {ι : Type} (S : Finset ι)
    {O : ι → Set Tr} (hO : ∀ i, IsOpen (O i)) : ∃ f, Btw Z.1 Z.2 f ∧
      rd k Z {N | ∀ i ∈ S, Occ N.rep (O i)} ≤
        chordal k (.two (avoid k) (avoid k) 0 0) {c | ∀ i ∈ S, Occ (f ∘ c.rep) (O i)} := by
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := rd_form hk (z := (M, Z)) hZ
  refine ⟨f, ⟨h1, h2, h3, h4⟩, ?_⟩
  have hm : MeasurableSet {N : Curve | ∀ i ∈ S, Occ N.rep (O i)} := by
    have e : {N : Curve | ∀ i ∈ S, Occ N.rep (O i)} = ⋂ i ∈ S, {N : Curve | Occ N.rep (O i)} := by ext; simp
    rw [e]
    exact Finset.measurableSet_biInter _ fun i _ => measurableSet_occ_rep (hO i)
  have hs := N9_4Fin.adj_sub hk
  have e2 : (Word.adjacent (avoid k) (avoid k)) = Word.two (avoid k) (avoid k) 0 0 := by
    unfold Word.adjacent Word.two; rw [neg_zero]
  rw [show rd k Z = rd k (M, Z).2 from rfl, h5]
  unfold inChart
  rw [Measure.map_apply_of_aemeasurable (N17_2Chart.aemeasurable_map isClosed_closure.isCompact h1.cont hs) hm]
  unfold adjLaw at hs ⊢
  rw [e2] at hs ⊢
  refine measure_mono_ae ?_
  filter_upwards [hs] with c hc h6 i hi
  exact (occ_map hc h1.cont (O i)).1 (h6 i hi)

/-- **The redrawn middle is bad at all sites.** -/
theorem mid_bad (hk : ordinary k) {θ : ℝ} (hθ : 0 < θ) : ∃ G : ℝ, 0 < G ∧ ∀ {A g d : ℝ}, 0 < A → 0 ≤ g → 0 < d →
    d ≤ 1 → ∃ (ρ : ℕ → ℝ) (δ : ℝ), (∀ n, 0 < ρ n) ∧ 0 < δ ∧ ∀ {M : Curve} {Z : Shields}, (M, Z) ∈ GP →
      ∀ {β : ℝ}, 0 ≤ β → β + G ≤ g → ∀ {ι : Type} (S : Finset ι) {h : ι → ℝ},
      (∀ i ∈ S, Apt (Zt Z) (h i) (A + 2 * g + 4) d) →
      (∀ f, Btw Z.1 Z.2 f → ∀ i ∈ S, ∀ κ, HasCut f β (h i + lv (A + g + 1) (A + 3 * g + 6) κ)) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 * A + 5 * g + 7 < |h i - h j|) → ∀ A' : ℝ,
      rd k Z {N | ∀ i ∈ S, Occ (zm (h i) N) (LpP A A' ρ ∪ OnP (NrP A δ (dl (h i) '' (Z.1.trace ∪ Z.2.trace))))} ≤
        ENNReal.ofReal (θ ^ S.card) := by
  have ha := avoid_low hk
  obtain ⟨G, hG, H⟩ := chart_bad hk ha ha 1 hθ
  refine ⟨G, hG, fun {A g d} hA hg hd hd1 => ?_⟩
  obtain ⟨ρ, q, δ, hρ, -, hδ, -, H1⟩ := H hA hg hd hd1
  refine ⟨ρ, δ, hρ, hδ, fun {M Z} hZ {β} hβ hβg {ι} S {h} hap hc hsp A' => ?_⟩
  obtain ⟨f, hf, h1⟩ := rd_le hk hZ S (O := fun i => sh (h i) (LpP A A' ρ ∪
    OnP (NrP A δ (dl (h i) '' (Z.1.trace ∪ Z.2.trace)))))
    fun i => isOpen_sh _ ((isOpen_LpP _ _ _).union (isOpen_OnP (isOpen_NrP _ _ _)))
  refine h1.trans ((measure_mono fun c hcc i hi => ?_).trans (H1 (x := 0) (y := 0) (Or.inl ⟨rfl, rfl⟩)
    (P := fun _ => True) (fun s _ => two_protects _ _ (by cases s <;> exact le_rfl)) (Φ := f) (K := Zt Z)
    hf.emb.cht.zp hβ hβg S (fun i _ => scn_btw hZ hf _ _) hap (fun i _ s => Or.inl trivial) (hc f hf) hsp A'))
  obtain ⟨s, u, t, hsu, hut, ho⟩ := hcc i hi
  refine ⟨s, u, t, hsu, hut, Or.inl (ho.imp_right fun h2 => ?_)⟩
  have h3 : dl (h i) '' (Z.1.trace ∪ Z.2.trace) ⊆ Kp (fun _ => True) (Zt Z) (h i) := by
    rintro _ ⟨p, hp | hp, rfl⟩
    · exact ⟨.left, trivial, p, hp, rfl⟩
    · exact ⟨.right, trivial, p, hp, rfl⟩
  have h4 : ∀ p, p ∈ NrP A δ (dl (h i) '' (Z.1.trace ∪ Z.2.trace)) →
      p ∈ NrP A δ (Kp (fun _ => True) (Zt Z) (h i)) := fun p hp =>
    ⟨hp.1, hp.2.imp fun y hy => ⟨h3 hy.1, hy.2⟩⟩
  exact ⟨h4 _ h2.1, h4 _ h2.2.1, h4 _ h2.2.2⟩

/-- **The redrawn middle returns at all sites.** -/
theorem mid_ret (hk : ordinary k) {θ : ℝ} (hθ : 0 < θ) : ∃ G : ℝ, 0 < G ∧ ∀ {M : Curve} {Z : Shields}, (M, Z) ∈ GP →
      ∀ {β g : ℝ}, 0 ≤ β → β + G ≤ g → ∀ {ι : Type} (S : Finset ι) {h : ι → ℝ} (ℓ : ℝ),
      (∀ f, Btw Z.1 Z.2 f → ∀ i ∈ S, HasCut f β (h i + ℓ)) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → g + 1 / 2 < |h i - h j|) →
      rd k Z {N | ∀ i ∈ S, Occ (zm (h i) N) (Rt ℓ g)} ≤ ENNReal.ofReal (θ ^ S.card) := by
  have ha := avoid_low hk
  obtain ⟨G, hG, H⟩ := ret_sites hk ha ha 1 hθ
  refine ⟨G, hG, fun {M Z} hZ {β g} hβ hβg {ι} S {h} ℓ hc hsp => ?_⟩
  obtain ⟨f, hf, h1⟩ := rd_le hk hZ S (O := fun i => sh (h i) (Rt ℓ g)) fun i => isOpen_sh _ (isOpen_Rt _ _)
  refine h1.trans ?_
  simp only [sh_rt]
  exact H (x := 0) (y := 0) (Or.inl ⟨rfl, rfl⟩) hf.emb.cht.zp hβ hβg S (hc f hf) fun i hi j hj hij => by
    rw [add_sub_add_right_eq_sub]; exact hsp i hi j hj hij

end IGBlueprint.Lib.N10_9Fin
