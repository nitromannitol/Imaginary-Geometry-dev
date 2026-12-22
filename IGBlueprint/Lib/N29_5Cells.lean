import IGBlueprint.Lib.N29_5PinOrder
import IGBlueprint.Lib.N29_5Jordan
import IGBlueprint.Lib.N29_1SharedArc

/-! # Node 29.5: the components of the gap are the excursion cells. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Bornology
open IGBlueprint.Lib.N29_1
open InteractingSLE.Foundations.ThetaCurve (arc arcInt IsArcFrom)
open InteractingSLE.WangWu (jordanIn JordanSides)
open LQGMetric.JordanMap (IsJordanCurve)

namespace IGBlueprint.Lib.N29_5

variable {a b c : Passage}

/-! ## The packed lines -/

theorem pt_inj : Function.Injective pt := OnePoint.coe_injective

theorem trace_line (p : Passage) (hp : ProperLine p.pos) :
    p.packedLine.trace = pt '' (phi p.pos '' Icc 0 1) := by
  rw [packedLine_eq, (curve_facts (line_facts hp).1 (line_facts hp).2).2.1, image_image]
  rfl

theorem precedes_line (p : Passage) (hp : ProperLine p.pos) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    p.packedLine.precedes (pt (phi p.pos u)) (pt (phi p.pos v)) ↔ u ≤ v := by
  rw [packedLine_eq]
  exact (curve_facts (line_facts hp).1 (line_facts hp).2).2.2.1 u hu v hv

theorem between_line (p : Passage) (hp : ProperLine p.pos) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (huv : u < v) :
    (p.packedLine.between (pt (phi p.pos u)) (pt (phi p.pos v))).trace =
        pt '' (phi p.pos '' Icc u v) ∧
      (p.packedLine.between (pt (phi p.pos u)) (pt (phi p.pos v))).openTrace =
        pt '' (phi p.pos '' Ioo u v) := by
  have h := curve_facts (line_facts hp).1 (line_facts hp).2
  rw [packedLine_eq, image_image, image_image]
  exact ⟨h.2.2.2.1 u hu v hv huv.le, h.2.2.2.2 u hu v hv huv⟩

theorem mem_Ioo_of_diamond (f : ℝ → ℂ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h : phi f u ∈ diamond) : u ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨lt_of_le_of_ne hu.1 fun e => ?_, lt_of_le_of_ne hu.2 fun e => ?_⟩
  · rw [← e, phi_zero] at h
    exact neg_one_notMem_diamond h
  · rw [e, phi_one] at h
    exact one_notMem_diamond h

theorem phi_diamond (f : ℝ → ℂ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : phi f u ∈ diamond :=
  phi_of_mem f hu ▸ dia_mem _

theorem mem_of_phi_mem {f : ℝ → ℂ} {S : Set ℂ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h : phi f u ∈ dia '' S) : u ∈ Ioo (0 : ℝ) 1 ∧ f (logit u) ∈ S := by
  obtain ⟨z, hz, e⟩ := h
  have hu' := mem_Ioo_of_diamond f hu (e ▸ dia_mem z)
  rw [phi_of_mem f hu'] at e
  exact ⟨hu', dia_injective e ▸ hz⟩

theorem phi_notMem_side {f : ℝ → ℂ} {S : Set ℂ} (h : Disjoint (range f) S) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : phi f u ∉ dia '' S := fun hm =>
  h.le_bot ⟨mem_range_self _, (mem_of_phi_mem hu hm).2⟩

theorem side_cover {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ} (hz : z ∈ diamond) :
    z ∈ dia '' upSet f ∨ z ∈ dia '' downSet f ∨ z ∈ phi f '' Icc 0 1 := by
  obtain ⟨-, -, -, hcov, -⟩ := hf.sides'
  have e := dia_diaInv hz
  by_cases h : diaInv z ∈ range f
  · obtain ⟨t, ht⟩ := h
    refine Or.inr (Or.inr ⟨logistic t, Ioo_subset_Icc_self (logistic_mem t), ?_⟩)
    rw [phi_logistic, ht, e]
  · have h1 : diaInv z ∈ upSet f ∪ downSet f := by rw [hcov]; exact h
    rcases h1 with h1 | h1
    exacts [Or.inl ⟨_, h1, e⟩, Or.inr (Or.inl ⟨_, h1, e⟩)]

theorem isOpen_sides {f : ℝ → ℂ} (hf : ProperLine f) :
    IsOpen (dia '' upSet f) ∧ IsOpen (dia '' downSet f) ∧ Disjoint (dia '' upSet f)
      (dia '' downSet f) ∧ IsPreconnected (dia '' upSet f) ∧
      IsPreconnected (dia '' downSet f) := by
  obtain ⟨hU, hD, hdisj, -, hUc, hDc, -⟩ := hf.sides'
  exact ⟨isOpen_image_dia hU, isOpen_image_dia hD, (disjoint_image_iff dia_injective).2 hdisj,
    hUc.image _ continuous_dia.continuousOn, hDc.image _ continuous_dia.continuousOn⟩

theorem image_dia_subset (S : Set ℂ) : dia '' S ⊆ diamond := by
  rintro w ⟨z, -, rfl⟩
  exact dia_mem z

theorem arc_isCompact {f : ℝ → ℂ} (hf : ProperLine f) {s t : ℝ} :
    IsCompact (phi f '' Icc s t) :=
  isCompact_Icc.image (continuous_phi hf)

/-- The common points of the two walls come in the same order. -/
theorem order_ac (hs : StripData a b c) (ho : OrderedPins a b c) {s t u v : ℝ}
    (hs' : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (e1 : phi a.pos s = phi c.pos u) (e2 : phi a.pos t = phi c.pos v) :
    s ≤ t ↔ u ≤ v := by
  have ha := properLine_of_line hs.1
  have hc := properLine_of_line hs.2.2.1
  have pin : ∀ {s u : ℝ}, s ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 → phi a.pos s = phi c.pos u →
      pt (phi a.pos s) ∈ Pins a c := by
    intro s u hs' hu e
    refine ⟨?_, ?_⟩
    · rw [trace_line a ha]
      exact mem_image_of_mem _ (mem_image_of_mem _ hs')
    · rw [trace_line c hc, e]
      exact mem_image_of_mem _ (mem_image_of_mem _ hu)
  have main : ∀ {s t u v : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 →
      v ∈ Icc (0 : ℝ) 1 → phi a.pos s = phi c.pos u → phi a.pos t = phi c.pos v → s ≤ t →
      u ≤ v := by
    intro s t u v hs' ht hu hv e1 e2 hst
    have h := (ho.2.2.2 _ (pin hs' hu e1) _ (pin ht hv e2) ((precedes_line a ha hs' ht).2 hst)).1
    rw [e1, e2] at h
    exact (precedes_line c hc hu hv).1 h
  refine ⟨main hs' ht hu hv e1 e2, fun h => ?_⟩
  by_contra hlt
  have h1 := main ht hs' hv hu e2 e1 (not_le.1 hlt).le
  have h2 : u = v := le_antisymm h h1
  have h3 : s = t := injOn_phi ha hs' ht (by rw [e1, e2, h2])
  exact hlt h3.le

/-! ## Excursions -/

/-- An excursion of the upper wall away from the lower wall. -/
structure Exc (a c : Passage) (u₁ u₂ v₁ v₂ : ℝ) : Prop where
  u1 : u₁ ∈ Icc (0 : ℝ) 1
  u2 : u₂ ∈ Icc (0 : ℝ) 1
  v1 : v₁ ∈ Icc (0 : ℝ) 1
  v2 : v₂ ∈ Icc (0 : ℝ) 1
  lt : u₁ < u₂
  miss : ∀ r ∈ Ioo u₁ u₂, phi c.pos r ∉ phi a.pos '' Icc 0 1
  e1 : phi a.pos v₁ = phi c.pos u₁
  e2 : phi a.pos v₂ = phi c.pos u₂

/-- The Jordan curve cut out by an excursion. -/
def loop (a c : Passage) (u₁ u₂ v₁ v₂ : ℝ) : Set ℂ :=
  phi a.pos '' Icc v₁ v₂ ∪ phi c.pos '' Icc u₁ u₂

/-- The cell of an excursion. -/
def cell (a c : Passage) (u₁ u₂ v₁ v₂ : ℝ) : Set ℂ := jordanIn (loop a c u₁ u₂ v₁ v₂)

variable {u₁ u₂ v₁ v₂ : ℝ}

theorem Exc.vlt (e : Exc a c u₁ u₂ v₁ v₂) (hs : StripData a b c) (ho : OrderedPins a b c) :
    v₁ < v₂ := by
  have hc := properLine_of_line hs.2.2.1
  refine lt_of_le_of_ne ((order_ac hs ho e.v1 e.v2 e.u1 e.u2 e.e1 e.e2).2 e.lt.le) fun h => ?_
  exact e.lt.ne (injOn_phi hc e.u1 e.u2 (by rw [← e.e1, ← e.e2, h]))

theorem Exc.mid_a (e : Exc a c u₁ u₂ v₁ v₂) (hs : StripData a b c) (ho : OrderedPins a b c)
    {s : ℝ} (h : s ∈ Ioo v₁ v₂) : phi a.pos s ∉ phi c.pos '' Icc 0 1 := by
  rintro ⟨r, hr, er⟩
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨e.v1.1.trans h.1.le, h.2.le.trans e.v2.2⟩
  have h1 : u₁ < r := lt_of_not_ge fun hle => not_le.2 h.1
    ((order_ac hs ho hs' e.v1 hr e.u1 er.symm e.e1).2 hle)
  have h2 : r < u₂ := lt_of_not_ge fun hle => not_le.2 h.2
    ((order_ac hs ho e.v2 hs' e.u2 hr e.e2 er.symm).2 hle)
  exact e.miss r ⟨h1, h2⟩ (er ▸ mem_image_of_mem _ hs')

theorem loop_jordan (e : Exc a c u₁ u₂ v₁ v₂) (hs : StripData a b c) (ho : OrderedPins a b c) :
    IsJordanCurve (loop a c u₁ u₂ v₁ v₂) := by
  have ha := properLine_of_line hs.1
  have hc := properLine_of_line hs.2.2.1
  have sub : ∀ (f : ℝ → ℂ), ProperLine f → ∀ p q : ℝ, p ∈ Icc (0 : ℝ) 1 → q ∈ Icc (0 : ℝ) 1 →
      p < q → IsArcFrom (fun t => phi f (p + (q - p) * t)) (phi f p) (phi f q) ∧
        arc (fun t => phi f (p + (q - p) * t)) = phi f '' Icc p q := by
    intro f hf p q hp hq hpq
    have hm : ∀ t ∈ Icc (0 : ℝ) 1, p + (q - p) * t ∈ Icc (0 : ℝ) 1 := by
      intro t ht
      constructor
      · nlinarith [ht.1, hp.1, sub_pos.2 hpq]
      · nlinarith [ht.2, hq.2, sub_pos.2 hpq]
    refine ⟨⟨((continuous_phi hf).comp (by fun_prop)).continuousOn, fun s hs' t ht h => ?_,
      by simp, by
        show phi f (p + (q - p) * 1) = phi f q
        congr 1; ring⟩, ?_⟩
    · have h1 := injOn_phi hf (hm s hs') (hm t ht) h
      exact mul_left_cancel₀ (sub_pos.2 hpq).ne' (add_left_cancel h1)
    · change (phi f ∘ fun t => p + (q - p) * t) '' Icc 0 1 = _
      rw [image_comp]
      congr 1
      have e : (fun t => p + (q - p) * t) = (fun x => p + x) ∘ fun x => (q - p) * x := rfl
      rw [e, image_comp, image_mul_left_Icc (sub_pos.2 hpq).le zero_le_one, image_const_add_Icc]
      congr 1 <;> ring
  obtain ⟨σ1, σ2⟩ := sub a.pos ha v₁ v₂ e.v1 e.v2 (e.vlt hs ho)
  obtain ⟨τ1, τ2⟩ := sub c.pos hc u₁ u₂ e.u1 e.u2 e.lt
  rw [← e.e1, ← e.e2] at τ1
  have h := InteractingSLE.Foundations.ThetaCurve.isJordanCurve_arc_union σ1 τ1 (by
    rw [σ2, τ2]
    rintro w ⟨⟨s, hs', rfl⟩, ⟨r, hr, er⟩⟩
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨e.v1.1.trans hs'.1, hs'.2.trans e.v2.2⟩
    rcases hr.1.eq_or_lt with h | h
    · exact Or.inl (by rw [← er, ← h, e.e1])
    rcases hr.2.eq_or_lt with h' | h'
    · exact Or.inr (by rw [mem_singleton_iff, ← er, h', e.e2])
    exact absurd (er ▸ mem_image_of_mem _ hs01) (e.miss r ⟨h, h'⟩))
  rwa [σ2, τ2] at h

theorem cell_props (e : Exc a c u₁ u₂ v₁ v₂) (hs : StripData a b c) (ho : OrderedPins a b c) :
    IsOpen (cell a c u₁ u₂ v₁ v₂) ∧ IsPreconnected (cell a c u₁ u₂ v₁ v₂) ∧
      IsBounded (cell a c u₁ u₂ v₁ v₂) ∧ (cell a c u₁ u₂ v₁ v₂).Nonempty ∧
      frontier (cell a c u₁ u₂ v₁ v₂) = loop a c u₁ u₂ v₁ v₂ := by
  obtain ⟨h1, h2, h3, h4, -, -, -, h5, -⟩ := JordanSides (loop_jordan e hs ho)
  exact ⟨h1, h2, h3, h4, h5⟩

theorem cell_closure (e : Exc a c u₁ u₂ v₁ v₂) (hs : StripData a b c) (ho : OrderedPins a b c) :
    closure (cell a c u₁ u₂ v₁ v₂) = cell a c u₁ u₂ v₁ v₂ ∪ loop a c u₁ u₂ v₁ v₂ := by
  obtain ⟨h1, -, -, -, h5⟩ := cell_props e hs ho
  rw [closure_eq_self_union_frontier, h5]

/-- A connected set off the loop which meets the cell lies in the cell. -/
theorem absorb {J S : Set ℂ} (hS : IsPreconnected S) (hd : Disjoint S J) {y : ℂ} (hy : y ∈ S)
    (hyD : y ∈ jordanIn J) : S ⊆ jordanIn J := by
  intro z hz
  have h : S ⊆ connectedComponentIn Jᶜ z :=
    hS.subset_connectedComponentIn hz hd.subset_compl_right
  refine ⟨fun hzJ => hd.le_bot ⟨hz, hzJ⟩, ?_⟩
  rw [connectedComponentIn_eq (h hy)]
  exact hyD.2

theorem loop_sub : loop a c u₁ u₂ v₁ v₂ ⊆ phi a.pos '' Icc v₁ v₂ ∪ phi c.pos '' Icc u₁ u₂ :=
  Subset.rfl

theorem cell_diamond (e : Exc a c u₁ u₂ v₁ v₂) : cell a c u₁ u₂ v₁ v₂ ⊆ diamond := by
  intro z hz
  by_contra hzd
  have h1 : 1 ≤ |z.re| + |z.im| := not_lt.1 hzd
  have hJ : ∀ w ∈ loop a c u₁ u₂ v₁ v₂, w ∈ diamond ∨ |w.re| + |w.im| = 1 := by
    have h : ∀ (f : ℝ → ℂ), ∀ r ∈ Icc (0 : ℝ) 1, phi f r ∈ diamond ∨
        |(phi f r).re| + |(phi f r).im| = 1 := by
      intro f r hr
      rcases phi_cases f hr with ⟨-, p⟩ | ⟨-, p⟩ | ⟨-, p⟩ <;> rw [p]
      · exact Or.inr (by norm_num)
      · exact Or.inr (by norm_num)
      · exact Or.inl (dia_mem _)
    rintro w (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact h _ r ⟨e.v1.1.trans hr.1, hr.2.trans e.v2.2⟩
    · exact h _ r ⟨e.u1.1.trans hr.1, hr.2.trans e.u2.2⟩
  set R : Set ℂ := (fun t : ℝ => ((1 + t : ℝ) : ℂ) * z) '' Ici 0 with hR
  have hz0 : z ∈ R := ⟨0, mem_Ici.2 le_rfl, by simp⟩
  have hRd : R ⊆ (loop a c u₁ u₂ v₁ v₂)ᶜ := by
    rintro w ⟨t, ht, rfl⟩ hw
    rcases (mem_Ici.1 ht).eq_or_lt with h | h
    · subst h
      simp only [add_zero, ofReal_one, one_mul] at hw
      exact hz.1 hw
    have h2 : 1 < |(((1 + t : ℝ) : ℂ) * z).re| + |(((1 + t : ℝ) : ℂ) * z).im| := by
      rw [re_ofReal_mul, im_ofReal_mul, abs_mul, abs_mul,
        abs_of_pos (by linarith : 0 < 1 + t)]
      nlinarith
    rcases hJ _ hw with h3 | h3
    · have h4 : |(((1 + t : ℝ) : ℂ) * z).re| + |(((1 + t : ℝ) : ℂ) * z).im| < 1 := h3
      linarith
    · linarith
  have hRc : IsPreconnected R := isPreconnected_Ici.image _ (by fun_prop : Continuous fun t : ℝ =>
    ((1 + t : ℝ) : ℂ) * z).continuousOn
  have hb : IsBounded R := hz.2.subset (hRc.subset_connectedComponentIn hz0 hRd)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 fun h => by
    rw [h] at h1
    norm_num at h1
  have h2 := hC _ (mem_image_of_mem _ (show |C| / ‖z‖ ∈ Ici (0 : ℝ) from
    mem_Ici.2 (by positivity)))
  have h3 : (0 : ℝ) ≤ |C| / ‖z‖ := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), add_mul, one_mul,
    div_mul_cancel₀ _ hzn.ne'] at h2
  linarith [le_abs_self C]

/-- A connected set off the loop which leaves the diamond misses the cell. -/
theorem cell_disjoint (e : Exc a c u₁ u₂ v₁ v₂) {S : Set ℂ} (hS : IsPreconnected S)
    (hd : Disjoint S (loop a c u₁ u₂ v₁ v₂)) {p : ℂ} (hp : p ∈ S) (hpd : p ∉ diamond) :
    Disjoint S (cell a c u₁ u₂ v₁ v₂) :=
  disjoint_left.2 fun _ hyS hyD => hpd (cell_diamond e (absorb hS hd hyS hyD hp))

theorem cell_off_a (e : Exc a c u₁ u₂ v₁ v₂) (hs : StripData a b c) (ho : OrderedPins a b c) :
    Disjoint (phi a.pos '' Icc 0 1) (cell a c u₁ u₂ v₁ v₂) := by
  have ha := properLine_of_line hs.1
  rw [disjoint_left]
  rintro w ⟨s, hs', rfl⟩ hD
  have outer : ∀ S : Set ℝ, IsPreconnected S → S ⊆ Icc 0 1 → Disjoint S (Icc v₁ v₂) →
      s ∈ S → (∃ r ∈ S, r = 0 ∨ r = 1) → False := by
    intro S hS hS1 hSv hsS ⟨r, hr, hr01⟩
    have hd : Disjoint (phi a.pos '' S) (loop a c u₁ u₂ v₁ v₂) := by
      rw [disjoint_left]
      rintro w ⟨t, ht, rfl⟩ (⟨t', ht', h⟩ | ⟨m, hm, h⟩)
      · have h1 : t' = t := injOn_phi ha ⟨e.v1.1.trans ht'.1, ht'.2.trans e.v2.2⟩ (hS1 ht) h
        exact hSv.le_bot ⟨ht, h1 ▸ ht'⟩
      · rcases hm.1.eq_or_lt with h1 | h1
        · have h2 : v₁ = t := injOn_phi ha e.v1 (hS1 ht) (by rw [e.e1, h1, h])
          exact hSv.le_bot ⟨ht, h2 ▸ ⟨le_rfl, (e.vlt hs ho).le⟩⟩
        rcases hm.2.eq_or_lt with h3 | h3
        · have h2 : v₂ = t := injOn_phi ha e.v2 (hS1 ht) (by rw [e.e2, ← h3, h])
          exact hSv.le_bot ⟨ht, h2 ▸ ⟨(e.vlt hs ho).le, le_rfl⟩⟩
        exact e.miss m ⟨h1, h3⟩ (h ▸ mem_image_of_mem _ (hS1 ht))
    have hp : phi a.pos r ∉ diamond := by
      rcases hr01 with rfl | rfl
      · rw [phi_zero]; exact neg_one_notMem_diamond
      · rw [phi_one]; exact one_notMem_diamond
    exact (cell_disjoint e (hS.image _ (continuous_phi ha).continuousOn) hd
      (mem_image_of_mem _ hr) hp).le_bot ⟨mem_image_of_mem _ hsS, hD⟩
  rcases lt_or_ge s v₁ with h | h
  · refine outer (Icc 0 s) isPreconnected_Icc (Icc_subset_Icc_right hs'.2) ?_ ⟨hs'.1, le_rfl⟩
      ⟨0, ⟨le_rfl, hs'.1⟩, Or.inl rfl⟩
    exact disjoint_left.2 fun t ht ht' => not_lt.2 ht'.1 (ht.2.trans_lt h)
  rcases lt_or_ge v₂ s with h' | h'
  · refine outer (Icc s 1) isPreconnected_Icc (Icc_subset_Icc_left hs'.1) ?_ ⟨le_rfl, hs'.2⟩
      ⟨1, ⟨hs'.2, le_rfl⟩, Or.inr rfl⟩
    exact disjoint_left.2 fun t ht ht' => not_lt.2 ht'.2 (h'.trans_le ht.1)
  exact hD.1 (Or.inl ⟨s, ⟨h, h'⟩, rfl⟩)

theorem cell_off_c (e : Exc a c u₁ u₂ v₁ v₂) (hs : StripData a b c) (ho : OrderedPins a b c) :
    Disjoint (phi c.pos '' Icc 0 1) (cell a c u₁ u₂ v₁ v₂) := by
  have hc := properLine_of_line hs.2.2.1
  rw [disjoint_left]
  rintro w ⟨s, hs', rfl⟩ hD
  have outer : ∀ S : Set ℝ, IsPreconnected S → S ⊆ Icc 0 1 → Disjoint S (Icc u₁ u₂) →
      s ∈ S → (∃ r ∈ S, r = 0 ∨ r = 1) → False := by
    intro S hS hS1 hSu hsS ⟨r, hr, hr01⟩
    have hd : Disjoint (phi c.pos '' S) (loop a c u₁ u₂ v₁ v₂) := by
      rw [disjoint_left]
      rintro w ⟨m, hm, rfl⟩ (⟨t, ht, h⟩ | ⟨m', hm', h⟩)
      · have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨e.v1.1.trans ht.1, ht.2.trans e.v2.2⟩
        have h1 : u₁ ≤ m := (order_ac hs ho e.v1 ht01 e.u1 (hS1 hm) e.e1 h).1 ht.1
        have h2 : m ≤ u₂ := (order_ac hs ho ht01 e.v2 (hS1 hm) e.u2 h e.e2).1 ht.2
        exact hSu.le_bot ⟨hm, h1, h2⟩
      · have h1 : m' = m := injOn_phi hc ⟨e.u1.1.trans hm'.1, hm'.2.trans e.u2.2⟩ (hS1 hm) h
        exact hSu.le_bot ⟨hm, h1 ▸ hm'⟩
    have hp : phi c.pos r ∉ diamond := by
      rcases hr01 with rfl | rfl
      · rw [phi_zero]; exact neg_one_notMem_diamond
      · rw [phi_one]; exact one_notMem_diamond
    exact (cell_disjoint e (hS.image _ (continuous_phi hc).continuousOn) hd
      (mem_image_of_mem _ hr) hp).le_bot ⟨mem_image_of_mem _ hsS, hD⟩
  rcases lt_or_ge s u₁ with h | h
  · refine outer (Icc 0 s) isPreconnected_Icc (Icc_subset_Icc_right hs'.2) ?_ ⟨hs'.1, le_rfl⟩
      ⟨0, ⟨le_rfl, hs'.1⟩, Or.inl rfl⟩
    exact disjoint_left.2 fun t ht ht' => not_lt.2 ht'.1 (ht.2.trans_lt h)
  rcases lt_or_ge u₂ s with h' | h'
  · refine outer (Icc s 1) isPreconnected_Icc (Icc_subset_Icc_left hs'.1) ?_ ⟨le_rfl, hs'.2⟩
      ⟨1, ⟨hs'.2, le_rfl⟩, Or.inr rfl⟩
    exact disjoint_left.2 fun t ht ht' => not_lt.2 ht'.2 (h'.trans_le ht.1)
  exact hD.1 (Or.inr ⟨s, ⟨h, h'⟩, rfl⟩)

/-- The packed open gap. -/
theorem cell_gap (e : Exc a c u₁ u₂ v₁ v₂) (hs : StripData a b c) (ho : OrderedPins a b c) :
    cell a c u₁ u₂ v₁ v₂ ⊆ dia '' upSet a.pos ∩ dia '' downSet c.pos := by
  have ha := properLine_of_line hs.1
  have hc := properLine_of_line hs.2.2.1
  obtain ⟨-, hpre, -, ⟨y, hy⟩, -⟩ := cell_props e hs ho
  have hcl := cell_closure e hs ho
  have side : ∀ (P Q : Set ℂ), IsOpen P → IsOpen Q → Disjoint P Q →
      cell a c u₁ u₂ v₁ v₂ ⊆ P ∪ Q → ∀ w ∈ loop a c u₁ u₂ v₁ v₂, w ∈ P →
      cell a c u₁ u₂ v₁ v₂ ⊆ P := by
    intro P Q hP hQ hPQ hsub w hw hwP
    have hwc : w ∈ closure (cell a c u₁ u₂ v₁ v₂) := by rw [hcl]; exact Or.inr hw
    obtain ⟨z, hzP, hzD⟩ := mem_closure_iff.1 hwc P hP hwP
    exact hpre.subset_left_of_subset_union hP hQ hPQ hsub ⟨z, hzD, hzP⟩
  obtain ⟨oUa, oDa, dA, -, -⟩ := isOpen_sides ha
  obtain ⟨oUc, oDc, dC, -, -⟩ := isOpen_sides hc
  have hvlt := e.vlt hs ho
  refine subset_inter ?_ ?_
  · set m := (u₁ + u₂) / 2 with hm
    have hm' : m ∈ Ioo u₁ u₂ := by
      constructor <;> rw [hm] <;> linarith [e.lt]
    have hm01 : m ∈ Ioo (0 : ℝ) 1 := ⟨e.u1.1.trans_lt hm'.1, hm'.2.trans_le e.u2.2⟩
    refine side _ (dia '' downSet a.pos) oUa oDa dA ?_ (phi c.pos m)
      (Or.inr (mem_image_of_mem _ (Ioo_subset_Icc_self hm'))) ?_
    · intro z hz
      rcases side_cover ha (cell_diamond e hz) with h | h | h
      exacts [Or.inl h, Or.inr h, absurd hz ((cell_off_a e hs ho).subset_compl_right h)]
    · rcases side_cover ha (phi_diamond c.pos hm01) with h | h | h
      · exact h
      · exact absurd h (phi_notMem_side (strip_lines hs c.pos (by simp)).2.1
          (Ioo_subset_Icc_self hm01))
      · exact absurd h (e.miss m hm')
  · set m := (v₁ + v₂) / 2 with hm
    have hm' : m ∈ Ioo v₁ v₂ := by
      constructor <;> rw [hm] <;> linarith
    have hm01 : m ∈ Ioo (0 : ℝ) 1 := ⟨e.v1.1.trans_lt hm'.1, hm'.2.trans_le e.v2.2⟩
    refine side _ (dia '' upSet c.pos) oDc oUc dC.symm ?_ (phi a.pos m)
      (Or.inl (mem_image_of_mem _ (Ioo_subset_Icc_self hm'))) ?_
    · intro z hz
      rcases side_cover hc (cell_diamond e hz) with h | h | h
      exacts [Or.inr h, Or.inl h, absurd hz ((cell_off_c e hs ho).subset_compl_right h)]
    · rcases side_cover hc (phi_diamond a.pos hm01) with h | h | h
      · exact absurd h (phi_notMem_side (strip_lines hs a.pos (by simp)).2.2
          (Ioo_subset_Icc_self hm01))
      · exact h
      · exact absurd h (e.mid_a hs ho hm')

theorem gap_off (hs : StripData a b c) :
    Disjoint (dia '' upSet a.pos ∩ dia '' downSet c.pos) (phi a.pos '' Icc 0 1) ∧
      Disjoint (dia '' upSet a.pos ∩ dia '' downSet c.pos) (phi c.pos '' Icc 0 1) := by
  have ha := properLine_of_line hs.1
  have hc := properLine_of_line hs.2.2.1
  constructor
  · rw [disjoint_right]
    rintro w ⟨u, hu, rfl⟩ h
    exact phi_notMem_side (disjoint_left.2 fun w hw h => notMem_of_mem_up ha h hw) hu h.1
  · rw [disjoint_right]
    rintro w ⟨u, hu, rfl⟩ h
    exact phi_notMem_side (disjoint_left.2 fun w hw h => notMem_of_mem_down hc h hw) hu h.2

theorem loop_subset_walls (e : Exc a c u₁ u₂ v₁ v₂) :
    loop a c u₁ u₂ v₁ v₂ ⊆ phi a.pos '' Icc 0 1 ∪ phi c.pos '' Icc 0 1 :=
  union_subset_union (image_mono (Icc_subset_Icc e.v1.1 e.v2.2))
    (image_mono (Icc_subset_Icc e.u1.1 e.u2.2))

theorem image_cell (e : Exc a c u₁ u₂ v₁ v₂) :
    dia '' (dia ⁻¹' cell a c u₁ u₂ v₁ v₂) = cell a c u₁ u₂ v₁ v₂ := by
  refine image_preimage_eq_of_subset fun w hw => ?_
  exact ⟨diaInv w, dia_diaInv (cell_diamond e hw)⟩

/-- The cell, in the logarithmic plane, is a component of the gap. -/
theorem cell_isComp (e : Exc a c u₁ u₂ v₁ v₂) (hs : StripData a b c) (ho : OrderedPins a b c)
    {z : ℂ} (hz : dia z ∈ cell a c u₁ u₂ v₁ v₂) :
    dia ⁻¹' cell a c u₁ u₂ v₁ v₂ = connectedComponentIn (a.gapRegion c) z := by
  change _ = connectedComponentIn (upSet a.pos ∩ downSet c.pos) z
  have hgap := cell_gap e hs ho
  have hsub : dia ⁻¹' cell a c u₁ u₂ v₁ v₂ ⊆ upSet a.pos ∩ downSet c.pos := by
    intro w hw
    obtain ⟨⟨x, hx, ex⟩, ⟨y, hy, ey⟩⟩ := hgap hw
    exact ⟨dia_injective ex ▸ hx, dia_injective ey ▸ hy⟩
  have hzg : z ∈ upSet a.pos ∩ downSet c.pos := hsub hz
  have hpre : IsPreconnected (dia ⁻¹' cell a c u₁ u₂ v₁ v₂) := by
    have e1 : dia ⁻¹' cell a c u₁ u₂ v₁ v₂ = diaInv '' cell a c u₁ u₂ v₁ v₂ := by
      conv_rhs => rw [← image_cell e]
      rw [image_image]
      simp only [diaInv_dia, image_id']
    rw [e1]
    exact (cell_props e hs ho).2.1.image _ (continuousOn_diaInv.mono (cell_diamond e))
  refine Subset.antisymm (hpre.subset_connectedComponentIn hz hsub) fun w hw => ?_
  have hV : dia '' connectedComponentIn (upSet a.pos ∩ downSet c.pos) z ⊆
      dia '' upSet a.pos ∩ dia '' downSet c.pos := by
    rw [← image_inter dia_injective]
    exact image_mono (connectedComponentIn_subset _ _)
  have hd : Disjoint (dia '' connectedComponentIn (upSet a.pos ∩ downSet c.pos) z)
      (loop a c u₁ u₂ v₁ v₂) :=
    (Disjoint.union_right (gap_off hs).1 (gap_off hs).2).mono hV (loop_subset_walls e)
  exact absorb (isPreconnected_connectedComponentIn.image _ continuous_dia.continuousOn) hd
    (mem_image_of_mem _ (mem_connectedComponentIn hzg)) hz (mem_image_of_mem _ hw)

theorem packed_image (e : Exc a c u₁ u₂ v₁ v₂) :
    packed '' (dia ⁻¹' cell a c u₁ u₂ v₁ v₂) = pt '' cell a c u₁ u₂ v₁ v₂ := by
  conv_rhs => rw [← image_cell e]
  rw [image_image]
  exact image_congr fun z _ => packed_eq z

theorem cell_isCell (e : Exc a c u₁ u₂ v₁ v₂) (hs : StripData a b c) (ho : OrderedPins a b c) :
    Cell a c (dia ⁻¹' cell a c u₁ u₂ v₁ v₂) (pt (phi a.pos v₁)) (pt (phi a.pos v₂)) := by
  have ha := properLine_of_line hs.1
  have hc := properLine_of_line hs.2.2.1
  obtain ⟨hopen, hpre, hbound, hne, hfr⟩ := cell_props e hs ho
  have hvlt := e.vlt hs ho
  have ex : pt (phi a.pos v₁) = pt (phi c.pos u₁) := congrArg pt e.e1
  have ey : pt (phi a.pos v₂) = pt (phi c.pos u₂) := congrArg pt e.e2
  obtain ⟨y, hy⟩ := hne
  have hyz : dia (diaInv y) = y := dia_diaInv (cell_diamond e hy)
  have hball : cell a c u₁ u₂ v₁ v₂ ⊆ ball 0 1 := by
    intro w hw
    have h1 : |w.re| + |w.im| < 1 := cell_diamond e hw
    exact mem_ball_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im w).trans_lt h1)
  have ha2 := between_line a ha e.v1 e.v2 hvlt
  have hc2 := between_line c hc e.u1 e.u2 e.lt
  rw [← ex, ← ey] at hc2
  refine ⟨?_, ?_, ?_, (precedes_line a ha e.v1 e.v2).2 hvlt.le, ?_, ?_, ?_, ?_⟩
  · refine ⟨diaInv y, ?_, cell_isComp e hs ho (by rw [hyz]; exact hy)⟩
    have h : diaInv y ∈ dia ⁻¹' cell a c u₁ u₂ v₁ v₂ := by
      rw [mem_preimage, hyz]
      exact hy
    rw [cell_isComp e hs ho (by rw [hyz]; exact hy)] at h
    exact connectedComponentIn_subset _ _ h
  · rw [packed_image e]
    exact (jordan_domain (loop_jordan e hs ho) hopen ⟨⟨y, hy⟩, hpre⟩ hball hfr).1
  · intro h
    exact hvlt.ne (injOn_phi ha e.v1 e.v2 (OnePoint.coe_injective h))
  · rw [ex, ey]
    exact (precedes_line c hc e.u1 e.u2).2 e.lt.le
  · rw [ha2.2, trace_line c hc, disjoint_image_iff pt_inj, disjoint_left]
    rintro w ⟨s, hs', rfl⟩ h
    exact e.mid_a hs ho hs' h
  · rw [hc2.2, trace_line a ha, disjoint_image_iff pt_inj, disjoint_left]
    rintro w ⟨r, hr, rfl⟩ h
    exact e.miss r hr h
  · rw [packed_image e, (frontier_pt hopen hbound).2, hfr, ha2.1, hc2.1]
    exact image_union _ _ _

/-! ## Every component of the gap is a cell -/

theorem exists_exc (hs : StripData a b c) (ho : OrderedPins a b c) {z : ℂ}
    (hz : z ∈ a.gapRegion c) :
    ∃ u₁ u₂ v₁ v₂, Exc a c u₁ u₂ v₁ v₂ ∧ dia z ∈ cell a c u₁ u₂ v₁ v₂ := by
  have ha := properLine_of_line hs.1
  have hc := properLine_of_line hs.2.2.1
  change z ∈ upSet a.pos ∩ downSet c.pos at hz
  obtain ⟨oUa, -, -, pUa, -⟩ := isOpen_sides ha
  obtain ⟨oUc, oDc, dC, -, pDc⟩ := isOpen_sides hc
  have hwU : dia z ∈ dia '' upSet a.pos := mem_image_of_mem _ hz.1
  have hwD : dia z ∈ dia '' downSet c.pos := mem_image_of_mem _ hz.2
  obtain ⟨H, -, hup⟩ := exists_low hc 0 0
  set q : ℂ := ⟨0, H + 1⟩ with hq
  have hqc : q ∈ upSet c.pos := hup q ⟨le_rfl, le_rfl⟩ (by simp [hq])
  have hqa : dia q ∈ dia '' upSet a.pos :=
    mem_image_of_mem _ (Above.up_subset ha hc (above_ac hs) hqc)
  have hpath : IsPathConnected (dia '' upSet a.pos) :=
    (oUa.isConnected_iff_isPathConnected).1 ⟨⟨_, hwU⟩, pUa⟩
  obtain ⟨π, hπ⟩ := hpath.joinedIn _ hwU _ hqa
  set g : ℝ → ℂ := ⇑π.extend with hg
  have hgc : Continuous g := π.continuous_extend
  have hgU : ∀ t, g t ∈ dia '' upSet a.pos := fun t => hπ _
  have hg0 : g 0 = dia z := π.extend_zero
  have hg1 : g 1 = dia q := π.extend_one
  have notC : ∀ w ∈ dia '' downSet c.pos, w ∉ phi c.pos '' Icc 0 1 := by
    rintro w hw ⟨u, hu, rfl⟩
    exact phi_notMem_side (disjoint_left.2 fun x hx h => notMem_of_mem_down hc h hx) hu hw
  have side : ∀ S : Set ℝ, IsPreconnected S → 0 ∈ S →
      (∀ t ∈ S, g t ∉ phi c.pos '' Icc 0 1) → ∀ t ∈ S, g t ∈ dia '' downSet c.pos := by
    intro S hS h0 hoff t ht
    have hsub : g '' S ⊆ dia '' downSet c.pos ∪ dia '' upSet c.pos := by
      rintro w ⟨s, hs', rfl⟩
      rcases side_cover hc (image_dia_subset _ (hgU s)) with h | h | h
      exacts [Or.inr h, Or.inl h, absurd h (hoff s hs')]
    exact (hS.image _ hgc.continuousOn).subset_left_of_subset_union oDc oUc dC.symm hsub
      ⟨_, mem_image_of_mem g h0, hg0 ▸ hwD⟩ (mem_image_of_mem _ ht)
  set T : Set ℝ := Icc 0 1 ∩ g ⁻¹' (phi c.pos '' Icc 0 1) with hT
  have hTc : IsCompact T :=
    isCompact_Icc.inter_right ((arc_isCompact hc).isClosed.preimage hgc)
  have hTne : T.Nonempty := by
    by_contra hne
    have h1 := side (Icc 0 1) isPreconnected_Icc ⟨le_rfl, zero_le_one⟩
      (fun t ht h => hne ⟨t, ht, h⟩) 1 ⟨zero_le_one, le_rfl⟩
    rw [hg1] at h1
    exact dC.le_bot ⟨mem_image_of_mem _ hqc, h1⟩
  obtain ⟨τ, ⟨hτ01, hτC⟩, hτmin⟩ := hTc.exists_isLeast hTne
  have hτ0 : 0 < τ := lt_of_le_of_ne hτ01.1 fun h => by
    rw [mem_preimage, ← h, hg0] at hτC
    exact notC _ hwD hτC
  have before : ∀ t ∈ Ico 0 τ, g t ∈ dia '' downSet c.pos := by
    refine side (Ico 0 τ) isPreconnected_Ico ⟨le_rfl, hτ0⟩ fun t ht h => ?_
    exact not_le.2 ht.2 (hτmin ⟨⟨ht.1, ht.2.le.trans hτ01.2⟩, h⟩)
  obtain ⟨r, hr, er⟩ := hτC
  have hr01 : r ∈ Ioo (0 : ℝ) 1 :=
    mem_Ioo_of_diamond c.pos hr (er ▸ image_dia_subset _ (hgU τ))
  have hpa : phi c.pos r ∉ phi a.pos '' Icc 0 1 := by
    rintro ⟨s, hs', h⟩
    have h1 : phi a.pos s ∈ dia '' upSet a.pos := by rw [h, er]; exact hgU τ
    exact phi_notMem_side (disjoint_left.2 fun x hx h => notMem_of_mem_up ha h hx) hs' h1
  have hclosed : IsClosed (phi c.pos ⁻¹' (phi a.pos '' Icc 0 1)) :=
    (arc_isCompact ha).isClosed.preimage (continuous_phi hc)
  have h0a : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1a : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨u₁, ⟨hu1, hu1a⟩, hu1max⟩ :=
    (isCompact_Icc.inter_right hclosed (s := Icc 0 r)).exists_isGreatest
      ⟨0, ⟨le_rfl, hr.1⟩, 0, h0a, by rw [phi_zero, phi_zero]⟩
  obtain ⟨u₂, ⟨hu2, hu2a⟩, hu2min⟩ :=
    (isCompact_Icc.inter_right hclosed (s := Icc r 1)).exists_isLeast
      ⟨1, ⟨hr.2, le_rfl⟩, 1, h1a, by rw [phi_one, phi_one]⟩
  have h1r : u₁ < r := lt_of_le_of_ne hu1.2 fun h => hpa (h ▸ hu1a)
  have h2r : r < u₂ := lt_of_le_of_ne hu2.1 fun h => hpa (h.symm ▸ hu2a)
  obtain ⟨v₁, hv1, ev1⟩ := hu1a
  obtain ⟨v₂, hv2, ev2⟩ := hu2a
  have e : Exc a c u₁ u₂ v₁ v₂ := by
    refine ⟨⟨hu1.1, hu1.2.trans hr.2⟩, ⟨hr.1.trans hu2.1, hu2.2⟩, hv1, hv2,
      h1r.trans h2r, fun m hm h => ?_, ev1, ev2⟩
    rcases le_total m r with hmr | hmr
    · exact not_le.2 hm.1 (hu1max ⟨⟨hu1.1.trans hm.1.le, hmr⟩, h⟩)
    · exact not_le.2 hm.2 (hu2min ⟨⟨hmr, hm.2.le.trans hu2.2⟩, h⟩)
  refine ⟨u₁, u₂, v₁, v₂, e, ?_⟩
  -- the first point of the upper wall is a boundary point of the cell
  obtain ⟨-, hDpre, -, ⟨y0, hy0⟩, -⟩ := cell_props e hs ho
  have hDgap := cell_gap e hs ho
  have hpcl : phi c.pos r ∈ closure (cell a c u₁ u₂ v₁ v₂) := by
    rw [cell_closure e hs ho]
    exact Or.inr (Or.inr ⟨r, ⟨h1r.le, h2r.le⟩, rfl⟩)
  have hconnD : IsConnected (dia '' downSet c.pos) := ⟨⟨_, hwD⟩, pDc⟩
  have hballD : dia '' downSet c.pos ⊆ ball 0 1 := by
    intro w hw
    have h1 : |w.re| + |w.im| < 1 := image_dia_subset _ hw
    exact mem_ball_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im w).trans_lt h1)
  have hloc := (jordan_domain (jordan_lower hc) oDc hconnD hballD (frontier_lower hc)).2
  obtain ⟨M, hM, S, hS, hUM, hSU⟩ := hloc (phi c.pos r)
    (Or.inl ⟨r, Ioo_subset_Icc_self hr01, rfl⟩) _
    ((arc_isCompact ha).isClosed.isOpen_compl.mem_nhds hpa)
  have hSJ : Disjoint S (loop a c u₁ u₂ v₁ v₂) := by
    refine Disjoint.mono_right (loop_subset_walls e) (Disjoint.union_right ?_ ?_)
    · exact disjoint_left.2 fun w hw => (hSU hw).2
    · exact disjoint_left.2 fun w hw => notC w (hSU hw).1
  obtain ⟨y, hyM, hyD⟩ := mem_closure_iff_nhds.1 hpcl M hM
  have hyS : y ∈ S := hUM ⟨(hDgap hyD).2, hyM⟩
  have hSD := absorb hS hSJ hyS hyD
  have hnear : ∀ᶠ t in 𝓝 τ, g t ∈ M := hgc.continuousAt.eventually_mem (er ▸ hM)
  obtain ⟨t, htM, ht0, htτ⟩ : ∃ t, g t ∈ M ∧ 0 < t ∧ t < τ := by
    have h1 : ∀ᶠ t in 𝓝[<] τ, g t ∈ M ∧ 0 < t ∧ t < τ :=
      (hnear.filter_mono nhdsWithin_le_nhds).and
        (((eventually_gt_nhds hτ0).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
    exact h1.exists
  have htD : g t ∈ cell a c u₁ u₂ v₁ v₂ := hSD (hUM ⟨before t ⟨ht0.le, htτ⟩, htM⟩)
  have hpathsub : g '' Icc 0 t ⊆ dia '' upSet a.pos ∩ dia '' downSet c.pos := by
    rintro w ⟨s, hs', rfl⟩
    exact ⟨hgU s, before s ⟨hs'.1, hs'.2.trans_lt htτ⟩⟩
  have hd : Disjoint (g '' Icc 0 t) (loop a c u₁ u₂ v₁ v₂) :=
    (Disjoint.union_right (gap_off hs).1 (gap_off hs).2).mono hpathsub (loop_subset_walls e)
  exact absorb (isPreconnected_Icc.image _ hgc.continuousOn) hd
    (mem_image_of_mem g ⟨ht0.le, le_rfl⟩) htD ⟨0, ⟨le_rfl, ht0.le⟩, hg0⟩

theorem exc_of_isComp (hs : StripData a b c) (ho : OrderedPins a b c) {U : Set ℂ}
    (hU : IsComp (a.gapRegion c) U) :
    ∃ u₁ u₂ v₁ v₂, Exc a c u₁ u₂ v₁ v₂ ∧ U = dia ⁻¹' cell a c u₁ u₂ v₁ v₂ := by
  obtain ⟨z, hz, rfl⟩ := hU
  obtain ⟨u₁, u₂, v₁, v₂, e, h⟩ := exists_exc hs ho hz
  exact ⟨u₁, u₂, v₁, v₂, e, (cell_isComp e hs ho h).symm⟩

end IGBlueprint.Lib.N29_5
