import IGBlueprint.Lib.N53_1FinFloStp

/-!
# Node 53.1: a flow path is unique

`flow_uniq`: two flow paths of one field from one point, with the same angle and the same side, are equal up to a change of time. It uses the persistence of the
short rays (`Pers`) and the comparison of two launches at one landing (`LateGo`). Everything here is deterministic.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (ang)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)
open IGBlueprint.Lib.N62_8Fin (Sample StageGoodD)
open IGBlueprint.Lib.N28_2Fin (Fol)

variable {ι : Type} {K : ℝ} {S : Set Sample} {q : ℕ → ℂ} {w : ι → Window × Window} {h : HField} {x : ℂ} {e : Side}

/-- The inverse of a clock. -/
theorem inv_clk {σ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn σ (Icc a b)) (hm : StrictMonoOn σ (Icc a b)) :
    ∃ R : ℝ → ℝ, ContinuousOn R (Icc (σ a) (σ b)) ∧ StrictMonoOn R (Icc (σ a) (σ b)) ∧ (∀ v ∈ Icc (σ a) (σ b), R v ∈ Icc a b ∧ σ (R v) = v) ∧
      ∀ t ∈ Icc a b, R (σ t) = t := by
  have hs : ∀ v ∈ Icc (σ a) (σ b), ∃ t ∈ Icc a b, σ t = v := fun v hv => intermediate_value_Icc hab hc hv
  choose! R hR hR' using hs
  have im : σ '' Icc a b = Icc (σ a) (σ b) := by
    refine Subset.antisymm ?_ fun v hv => ⟨R v, hR v hv, hR' v hv⟩
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hm.monotoneOn ⟨le_rfl, hab⟩ ht ht.1, hm.monotoneOn ht ⟨hab, le_rfl⟩ ht.2⟩
  have hl : ∀ t ∈ Icc a b, R (σ t) = t := fun t ht => by
    have h1 : σ t ∈ Icc (σ a) (σ b) := im ▸ ⟨t, ht, rfl⟩
    exact hm.injOn (hR _ h1) ht (hR' _ h1)
  refine ⟨R, ?_, fun v hv v' hv' hlt => ?_, fun v hv => ⟨hR v hv, hR' v hv⟩, hl⟩
  · rw [← im]
    refine continuousOn_iff_isClosed.2 fun t ht => ⟨σ '' (t ∩ Icc a b), ?_, ?_⟩
    · exact ((isCompact_Icc.inter_left ht).image_of_continuousOn (hc.mono inter_subset_right)).isClosed
    · ext v; constructor
      · rintro ⟨h1, s, hs, rfl⟩
        exact ⟨⟨s, ⟨by simpa [hl s hs] using h1, hs⟩, rfl⟩, s, hs, rfl⟩
      · rintro ⟨⟨s, hs, rfl⟩, h2⟩
        exact ⟨by simpa [hl s hs.2] using hs.1, h2⟩
  · by_contra h1
    have := hm.monotoneOn (hR v' hv') (hR v hv) (not_lt.1 h1)
    rw [hR' v hv, hR' v' hv'] at this
    exact absurd hlt (not_lt.2 this)

/-- Two clocks which start at the same value are read in each other. -/
theorem meet_clk {ρ σ : ℝ → ℝ} {s s₁ t t₁ : ℝ} (hs : s < s₁) (ht : t < t₁) (cρ : ContinuousOn ρ (Icc s s₁)) (mρ : StrictMonoOn ρ (Icc s s₁))
    (cσ : ContinuousOn σ (Icc t t₁)) (mσ : StrictMonoOn σ (Icc t t₁)) (h0 : ρ s = σ t) :
    ∃ s' ∈ Ioc s s₁, ∃ κ : ℝ → ℝ, κ s = t ∧ ContinuousOn κ (Icc s s') ∧ StrictMonoOn κ (Icc s s') ∧ ∀ r ∈ Icc s s', κ r ∈ Icc t t₁ ∧ σ (κ r) = ρ r := by
  obtain ⟨R, cR, mR, hR, hl⟩ := inv_clk ht.le cσ mσ
  have h1 : σ t < σ t₁ := mσ ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht
  have h2 : ∀ᶠ r in 𝓝[Icc s s₁] s, ρ r < σ t₁ := (cρ s ⟨le_rfl, hs.le⟩).eventually_lt_const (h0 ▸ h1)
  have h3 : ∀ᶠ r in 𝓝[>] s, ρ r < σ t₁ ∧ r ∈ Ioc s s₁ :=
    (h2.filter_mono (by rw [← nhdsWithin_Ioo_eq_nhdsGT hs]; exact nhdsWithin_mono _ Ioo_subset_Icc_self)).and (Ioc_mem_nhdsGT hs)
  obtain ⟨s', h4, h5⟩ := h3.exists
  have hI : Icc s s' ⊆ Icc s s₁ := Icc_subset_Icc_right h5.2
  have hm : MapsTo ρ (Icc s s') (Icc (σ t) (σ t₁)) := fun r hr =>
    ⟨h0 ▸ mρ.monotoneOn ⟨le_rfl, hs.le⟩ (hI hr) hr.1, (mρ.monotoneOn (hI hr) ⟨h5.1.le, h5.2⟩ hr.2).trans h4.le⟩
  exact ⟨s', h5, R ∘ ρ, by show R (ρ s) = t; rw [h0, hl t ⟨le_rfl, ht.le⟩], cR.comp (cρ.mono hI) hm, mR.comp (mρ.mono hI) hm, fun r hr => hR _ (hm hr)⟩

/-! ### Changes of the clock -/

variable {β β' : ℝ → ℂ} {κ : ℝ → ℝ} {t t' T T' : ℝ}

theorem fol_img (hF : Fol β β' 0 t κ) (h0 : κ 0 = 0) {r : ℝ} (hr : r ∈ Icc 0 t) : β '' Icc 0 r = β' '' Icc 0 (κ r) ∧ β '' Ico 0 r = β' '' Ico 0 (κ r) := by
  have hF' := hF.mono' le_rfl hr.2
  have m0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr.1⟩
  have mr : r ∈ Icc 0 r := ⟨hr.1, le_rfl⟩
  have key : ∀ v ∈ Icc 0 (κ r), ∃ u ∈ Icc 0 r, κ u = v := fun v hv => intermediate_value_Icc hr.1 hF'.cont (h0.symm ▸ hv)
  constructor <;> ext z <;> constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨κ u, h0 ▸ hF'.maps hu, hF'.pos u hu⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨u, hu, rfl⟩ := key v hv
    exact ⟨u, hu, (hF'.pos u hu).symm⟩
  · rintro ⟨u, hu, rfl⟩
    have hu' := Ico_subset_Icc_self hu
    exact ⟨κ u, ⟨(h0 ▸ hF'.maps hu').1, hF'.mono hu' mr hu.2⟩, hF'.pos u hu'⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨u, hu, rfl⟩ := key v (Ico_subset_Icc_self hv)
    exact ⟨u, ⟨hu.1, lt_of_le_of_ne hu.2 fun e => by rw [e] at hv; exact lt_irrefl _ hv.2⟩, (hF'.pos u hu).symm⟩

/-- As `fol_img`, for a later start. -/
theorem fol_imgv {v r : ℝ} (hF : Fol β β' v r κ) (hr : v ≤ r) : β '' Icc v r = β' '' Icc (κ v) (κ r) ∧ β '' Ico v r = β' '' Ico (κ v) (κ r) := by
  have mv : v ∈ Icc v r := ⟨le_rfl, hr⟩
  have mr : r ∈ Icc v r := ⟨hr, le_rfl⟩
  have key : ∀ y ∈ Icc (κ v) (κ r), ∃ u ∈ Icc v r, κ u = y := fun y hy => intermediate_value_Icc hr hF.cont hy
  constructor <;> ext z <;> constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨κ u, hF.maps hu, hF.pos u hu⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨u, hu, rfl⟩ := key y hy
    exact ⟨u, hu, (hF.pos u hu).symm⟩
  · rintro ⟨u, hu, rfl⟩
    have hu' := Ico_subset_Icc_self hu
    exact ⟨κ u, ⟨(hF.maps hu').1, hF.mono hu' mr hu.2⟩, hF.pos u hu'⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨u, hu, rfl⟩ := key y (Ico_subset_Icc_self hy)
    exact ⟨u, ⟨hu.1, lt_of_le_of_ne hu.2 fun e => by rw [e] at hy; exact lt_irrefl _ hy.2⟩, (hF.pos u hu).symm⟩

theorem cap_tr {r₀ : ℝ} {O : Set ℂ} {s : Side} {ρ : ℝ} {X : Stage} {g : HField} {f : ℂ → ℂ} {α : ℂ → ℝ} (hF : Fol β β' 0 t κ) (h0 : κ 0 = 0)
    (hr : r₀ ∈ Icc 0 t) (C : Cap K S h e β r₀ O s ρ X g f α) : Cap K S h e β' (κ r₀) O s ρ X g f α := by
  obtain ⟨v, hv, hi, h1, h2⟩ := C.old
  have hv' : v ∈ Icc 0 t := ⟨hv.1, hv.2.le.trans hr.2⟩
  have hF' : Fol β β' v r₀ κ := hF.mono' hv.1 hr.2
  obtain ⟨e1, e2⟩ := fol_imgv hF' hv.2.le
  refine ⟨C.good, C.mem, C.cont, C.inj, C.diff, C.lift, C.up, C.near, C.root.trans (hF.pos _ hr).symm, C.free, ⟨κ v,
    ⟨h0 ▸ hF.mono.monotoneOn ⟨le_rfl, hv.1.trans hv'.2⟩ hv' hv.1, hF.mono hv' hr hv.2⟩, fun a ha b hb e => ?_, fun x hx hx' => e2 ▸ h1 x hx hx', e1 ▸ h2⟩, C.field⟩
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hv.2.le hF'.cont ha
  obtain ⟨u', hu', rfl⟩ := intermediate_value_Icc hv.2.le hF'.cont hb
  rw [hF'.pos u hu, hF'.pos u' hu'] at e
  rw [hi hu hu' e]

theorem fol_inv (hF : Fol β β' 0 t κ) (h0 : κ 0 = 0) (ht : 0 ≤ t) : ∃ R : ℝ → ℝ, R 0 = 0 ∧ (∀ r ∈ Icc 0 t, R (κ r) = r) ∧ Fol β' β 0 (κ t) R := by
  obtain ⟨R, cR, mR, hR, hl⟩ := inv_clk ht hF.cont hF.mono
  rw [h0] at cR mR hR
  exact ⟨R, by have := hl 0 ⟨le_rfl, ht⟩; rwa [h0] at this, hl, cR, mR, fun v hv => by
    have h1 := hF.pos _ (hR v hv).1
    rw [(hR v hv).2] at h1; exact h1.symm⟩

theorem fol_join {p r : ℝ} {σ τ : ℝ → ℝ} (h : Fol β β' p t σ) (h' : Fol β β' t r τ) (e : τ t = σ t) (hpt : p ≤ t) (htr : t ≤ r) :
    ∃ ρ, EqOn ρ σ (Icc p t) ∧ ρ r = τ r ∧ Fol β β' p r ρ := by
  have e1 : EqOn (fun x => if x ≤ t then σ x else τ x) σ (Icc p t) := fun x hx => ite_eq_left hx.2
  have e2 : EqOn (fun x => if x ≤ t then σ x else τ x) τ (Icc t r) := fun x hx => by
    by_cases hxt : x ≤ t
    · have : x = t := le_antisymm hxt hx.1
      subst this; exact (ite_eq_left hxt).trans e.symm
    · exact ite_eq_right hxt
  have hu : Icc p r = Icc p t ∪ Icc t r := (Icc_union_Icc_eq_Icc hpt htr).symm
  refine ⟨fun x => if x ≤ t then σ x else τ x, e1, e2 ⟨htr, le_rfl⟩, ?_, ?_, fun x hx => ?_⟩
  · rw [hu]; exact (h.cont.congr e1).union_of_isClosed (h'.cont.congr e2) isClosed_Icc isClosed_Icc
  · rw [hu]; exact (h.mono.congr e1.symm).union (h'.mono.congr e2.symm) (isGreatest_Icc hpt) (isLeast_Icc htr)
  · rcases le_total x t with hxt | hxt
    · rw [show (if x ≤ t then σ x else τ x) = σ x from e1 ⟨hx.1, hxt⟩]; exact h.pos x ⟨hx.1, hxt⟩
    · rw [show (if x ≤ t then σ x else τ x) = τ x from e2 ⟨hxt, hx.2⟩]; exact h'.pos x ⟨hxt, hx.2⟩

/-- **Two launches at one landing** go on together. -/
def LateGo (K : ℝ) (S : Set Sample) (h : HField) (e : Side) : Prop :=
  ∀ (β : ℝ → ℂ) (t : ℝ), 0 < t → ContinuousOn β (Icc 0 t) → (∀ r ∈ Icc 0 t, β r ∈ closure H) → (β t).im = 0 → (β t).re ≠ 0 →
    ∀ O O' s s' ρ ρ' X X' g g' f f' α α', Cap K S h e β t O s ρ X g f α → Cap K S h e β t O' s' ρ' X' g' f' α' →
      ∃ u ∈ Ioo (0 : ℝ) 1, ∃ χ : ℝ → ℝ, χ 0 = 0 ∧ ContinuousOn χ (Icc 0 u) ∧ StrictMonoOn χ (Icc 0 u) ∧ ∀ r ∈ Icc 0 u, χ r ∈ Ico (0 : ℝ) 1 ∧
        ∃ z ∈ closure (halfDisk 2), ∃ z' ∈ closure (halfDisk 2), X.path.run r = pt z ∧ X'.path.run (χ r) = pt z' ∧ f z = f' z'

theorem pt_ij {a b : ℂ} (h : pt a = pt b) : a = b := OnePoint.coe_injective h

/-- Two clocks on one stage give a common clock. -/
theorem rid_go {X X' : Stage} {f f' : ℂ → ℂ} {a b b' u₁ : ℝ} {σ σ' χ : ℝ → ℝ} (R : Rid X f β a b σ) (R' : Rid X' f' β' (χ a) b' σ') (hab : a < b) (hb' : χ a < b')
    (hu : a < u₁) (χc : ContinuousOn χ (Icc a u₁)) (χm : StrictMonoOn χ (Icc a u₁))
    (hχ : ∀ r ∈ Icc a u₁, ∃ z ∈ closure (halfDisk 2), ∃ z' ∈ closure (halfDisk 2), X.path.run r = pt z ∧ X'.path.run (χ r) = pt z' ∧ f z = f' z') :
    ∃ s > σ a, ∃ κ, κ (σ a) = σ' (χ a) ∧ κ s ≤ σ' b' ∧ Fol β β' (σ a) s κ := by
  -- the common time of the stage
  obtain ⟨m, hm, hmI⟩ : ∃ m, χ m < b' ∧ m ∈ Ioc a (min b u₁) := by
    have h1 : ∀ᶠ r in 𝓝[>] a, χ r < b' := by
      refine ((χc a ⟨le_rfl, hu.le⟩).eventually_lt_const hb').filter_mono ?_
      rw [← nhdsWithin_Ioo_eq_nhdsGT hu]; exact nhdsWithin_mono _ Ioo_subset_Icc_self
    exact (h1.and (Ioc_mem_nhdsGT (lt_min hab hu))).exists
  have i1 : Icc a m ⊆ Icc a b := Icc_subset_Icc_right (hmI.2.trans (min_le_left _ _))
  have i2 : Icc a m ⊆ Icc a u₁ := Icc_subset_Icc_right (hmI.2.trans (min_le_right _ _))
  have i3 : MapsTo χ (Icc a m) (Icc (χ a) b') := fun r hr =>
    ⟨χm.monotoneOn ⟨le_rfl, hu.le⟩ (i2 hr) hr.1, (χm.monotoneOn (i2 hr) (i2 ⟨hmI.1.le, le_rfl⟩) hr.2).trans hm.le⟩
  obtain ⟨V, cV, mV, hV, hl⟩ := inv_clk hmI.1.le (R.cont.mono i1) (R.mono.mono i1)
  have hms : MapsTo V (Icc (σ a) (σ m)) (Icc a m) := fun v hv => (hV v hv).1
  have ha := hl a ⟨le_rfl, hmI.1.le⟩
  have hm' := hl m ⟨hmI.1.le, le_rfl⟩
  refine ⟨σ m, R.mono (i1 ⟨le_rfl, hmI.1.le⟩) (i1 ⟨hmI.1.le, le_rfl⟩) hmI.1, σ' ∘ χ ∘ V, by simp only [Function.comp_apply, ha],
    by simp only [Function.comp_apply, hm']; exact R'.mono.monotoneOn (i3 ⟨hmI.1.le, le_rfl⟩) ⟨hb'.le, le_rfl⟩ hm.le,
    R'.cont.comp ((χc.mono i2).comp cV hms) (i3.comp hms), R'.mono.comp ((χm.mono i2).comp mV hms) (i3.comp hms), fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := hV v hv
  obtain ⟨z, -, z', -, e1, e2, e3⟩ := hχ _ (i2 h1)
  obtain ⟨y, -, e4, e5⟩ := R.along _ (i1 h1)
  obtain ⟨y', -, e6, e7⟩ := R'.along _ (i3 h1)
  have e8 := pt_ij (e1.symm.trans e4); have e9 := pt_ij (e2.symm.trans e6)
  show β' (σ' (χ (V v))) = β v
  rw [← e7, ← e9, ← e3, e8, e5, h2]

/-- A cap which begins before the contact. -/
theorem erl_go {s : ℝ} (hs : s ∈ Ioo 0 T) (h0 : κ 0 = 0) (hκ : Fol β β' 0 s κ) {O O' : Set ℂ}
    (hO' : ∀ r₀ ∈ Ioo 0 s, ∀ s₁ ρ X g f α, Cap K S h e β r₀ O s₁ ρ X g f α →
      ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ σ, σ 0 = r₀ → σ t₁ = s → Rid X f β 0 t₁ σ → ∃ t₂ ∈ Ioo t₁ 1, ∃ τ, τ t₁ = s ∧ τ t₂ ≤ T ∧ Rid X f β t₁ t₂ τ)
    (hP' : ∀ r₀ ∈ Ioo 0 (κ s), ∀ s₁ ρ X g f α, Cap K S h e β' r₀ O' s₁ ρ X g f α →
      ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ σ, σ 0 = r₀ → σ t₁ = κ s → Rid X f β' 0 t₁ σ → ∃ t₂ ∈ Ioo t₁ 1, ∃ τ, τ t₁ = κ s ∧ τ t₂ ≤ T' ∧ Rid X f β' t₁ t₂ τ)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo 0 s) {s₁ : Side} {ρ₁ : ℝ} {X : Stage} {g : HField} {f : ℂ → ℂ} {α : ℂ → ℝ} (C : Cap K S h e β r₀ (O ∩ O') s₁ ρ₁ X g f α)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1) {σ : ℝ → ℝ} (σ0 : σ 0 = r₀) (σ1 : σ t₁ = s) (R : Rid X f β 0 t₁ σ) :
    ∃ s₁ > s, ∃ κ', κ' s = κ s ∧ κ' s₁ ≤ T' ∧ Fol β β' s s₁ κ' := by
  have mss : s ∈ Icc 0 s := ⟨hs.1.le, le_rfl⟩
  have Ca : Cap K S h e β r₀ O s₁ ρ₁ X g f α := { C with near := fun z hz => (C.near hz).1 }
  have Cb : Cap K S h e β r₀ O' s₁ ρ₁ X g f α := { C with near := fun z hz => (C.near hz).2 }
  have hr₀' := Ioo_subset_Icc_self hr₀
  obtain ⟨t₂, ht₂, τ, τ0, τT, R2⟩ := hO' r₀ hr₀ _ _ _ _ _ _ Ca t₁ ht₁ σ σ0 σ1 R
  have hσ : MapsTo σ (Icc 0 t₁) (Icc 0 s) := fun u hu => by
    have h1 := R.mono.monotoneOn ⟨le_rfl, ht₁.1.le⟩ hu hu.1
    have h2 := R.mono.monotoneOn hu ⟨ht₁.1.le, le_rfl⟩ hu.2
    rw [σ0] at h1; rw [σ1] at h2; exact ⟨hr₀.1.le.trans h1, h2⟩
  obtain ⟨t₃, ht₃, τ', τ0', τT', R3⟩ := hP' (κ r₀) ⟨h0 ▸ hκ.mono ⟨le_rfl, hs.1.le⟩ hr₀' hr₀.1, hκ.mono hr₀' mss hr₀.2⟩ _ _ _ _ _ _ (cap_tr hκ h0 hr₀' Cb) t₁ ht₁ (κ ∘ σ)
    (by simp only [Function.comp_apply, σ0]) (by simp only [Function.comp_apply, σ1]) ⟨hκ.cont.comp R.cont hσ, hκ.mono.comp R.mono hσ, fun u hu => by
      obtain ⟨z, h1, h2, h3⟩ := R.along u hu
      exact ⟨z, h1, h2, h3.trans (hκ.pos _ (hσ hu)).symm⟩⟩
  obtain ⟨s₁, h2, κ', k1, k2, k3⟩ := rid_go R2 (χ := id) R3 ht₂.1 ht₃.1 ht₂.1 continuousOn_id (strictMono_id.strictMonoOn _) fun r hr => by
    obtain ⟨z, h1, h2, -⟩ := R2.along r hr
    have h3 := N62_8Fin.base_sub_closure h1
    exact ⟨z, h3, z, h3, h2, h2, rfl⟩
  rw [τ0] at h2 k1 k3
  exact ⟨s₁, h2, κ', k1.trans τ0', k2.trans τT', k3⟩

/-- **One step at a contact.** -/
theorem cont_go (hL : LateGo K S h e) (hF : Flo K S q w h x e β T) (hF' : Flo K S q w h x e β' T') {s : ℝ} (hs : s ∈ Ioo 0 T) (hz : (β s).im = 0)
    (h0 : κ 0 = 0) (hκ : Fol β β' 0 s κ) (h1 : κ s < T') : ∃ s₁ > s, ∃ κ', κ' s = κ s ∧ κ' s₁ ≤ T' ∧ Fol β β' s s₁ κ' := by
  have mss : s ∈ Icc 0 s := ⟨hs.1.le, le_rfl⟩
  have kpos : 0 < κ s := h0 ▸ hκ.mono ⟨le_rfl, hs.1.le⟩ mss hs.1
  have e0 : β' (κ s) = β s := hκ.pos s mss
  obtain ⟨V, V0, Vl, hV⟩ := fol_inv hκ h0 hs.1.le
  obtain ⟨O, hO, hO'⟩ := hF.goE s hs hz
  obtain ⟨O', hP, hP'⟩ := hF'.goE (κ s) ⟨kpos, h1⟩ (e0 ▸ hz)
  obtain ⟨r₀, hr₀, s₁, ρ₁, X, g, f, α, C, ⟨hlt, t₁, ht₁, σ, σ0, σ1, R⟩ | ⟨rfl, t₁, ht₁, σ, σ0, -, R⟩⟩ := hF.con s hs hz (O ∩ O') (inter_mem hO (e0 ▸ hP))
  · exact erl_go hs h0 hκ hO' hP' ⟨hr₀.1, hlt⟩ C ht₁ σ0 σ1 R
  obtain ⟨r₁, hr₁, s₂, ρ₂, X', g', f', α', C', ⟨hlt, t₂, ht₂, σ', σ0', σT, R'⟩ | ⟨rfl, t₂, ht₂, σ', σ0', σT, R'⟩⟩ := hF'.con (κ r₀) ⟨kpos, h1⟩ (e0 ▸ hz) (O' ∩ O) (inter_mem hP (e0.symm ▸ hO))
  · -- the same with the two paths exchanged
    have Vs := Vl r₀ mss
    obtain ⟨s₁, h3, κ', k1, k2, k3⟩ := erl_go ⟨kpos, h1⟩ V0 hV hP' (Vs.symm ▸ hO') ⟨hr₁.1, hlt⟩ C' ht₂ σ0' σT R'
    rw [Vs] at k1
    obtain ⟨m, hm, hmT⟩ : ∃ m ∈ Ioc (κ r₀) s₁, m ≤ T' := ⟨min s₁ T', ⟨lt_min h3 h1, min_le_left _ _⟩, min_le_right _ _⟩
    have k4 := k3.mono' le_rfl hm.2
    obtain ⟨R₁, cR, mR, hR, hl⟩ := inv_clk hm.1.le k4.cont k4.mono
    have l1 := hl _ ⟨le_rfl, hm.1.le⟩
    have l2 := hl _ ⟨hm.1.le, le_rfl⟩
    rw [k1] at l1 cR mR hR
    refine ⟨κ' m, k1 ▸ k4.mono ⟨le_rfl, hm.1.le⟩ ⟨hm.1.le, le_rfl⟩ hm.1, R₁, l1, l2.le.trans hmT, cR, mR, fun v hv => ?_⟩
    have h5 := k4.pos _ (hR v hv).1
    rw [(hR v hv).2] at h5; exact h5.symm
  · have C'' := cap_tr hV V0 ⟨kpos.le, le_rfl⟩ C'
    rw [Vl r₀ mss] at C''
    obtain ⟨u, hu, χ, χ0, χc, χm, hχ⟩ := hL β r₀ hs.1 (hF.cont.mono (Icc_subset_Icc_right hs.2.le)) (fun r hr => by
      rcases hF.mem r ⟨hr.1, hr.2.trans_lt hs.2⟩ with h | h
      · exact subset_closure h
      · rw [show closure H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]; exact h.1.ge) hz (((hF.mem r₀ ⟨hs.1.le, hs.2⟩).resolve_left fun h => absurd hz (ne_of_gt (show 0 < (β r₀).im from h))).2) _ _ _ _ _ _ _ _ _ _ _ _ _ _ C C''
    obtain ⟨s₁, h2, κ', k1, k2, k3⟩ := rid_go R (χ := χ) (χ0.symm ▸ R') ht₁.1 (χ0.symm ▸ ht₂.1) hu.1 χc χm fun r hr => (hχ r hr).2
    rw [σ0] at h2 k1 k3
    rw [χ0, σ0'] at k1
    exact ⟨s₁, h2, κ', k1, k2.trans σT, k3⟩

/-- **One step inside.** -/
theorem in_go (hP : Pers K q w h e) (hF : Flo K S q w h x e β T) (hF' : Flo K S q w h x e β' T') {s : ℝ} (hs : s ∈ Ioo 0 T) (hz : β s ∈ H)
    (h0 : κ 0 = 0) (hκ : Fol β β' 0 s κ) (hT' : κ s < T') : ∃ s₁ > s, ∃ κ', κ' s = κ s ∧ κ' s₁ ≤ T' ∧ Fol β β' s s₁ κ' := by
  have mss : s ∈ Icc 0 s := ⟨hs.1.le, le_rfl⟩
  have kpos : 0 < κ s := h0 ▸ hκ.mono ⟨le_rfl, hs.1.le⟩ mss hs.1
  have e0 : β' (κ s) = β s := hκ.pos s mss
  obtain ⟨u, hu, v, hv, p, σ, σu, A⟩ := hF.cover s hs hz
  obtain ⟨u', hu', v', hv', p', σ', σu', A'⟩ := hF'.cover (κ s) ⟨kpos, hT'⟩ (e0.symm ▸ hz)
  have huv' : u' ≤ v' := (hu'.2.trans hv'.1).le
  have huv : u ≤ v := (hu.2.trans hv.1).le
  -- before `s`
  obtain ⟨r₀, hr₀, hr₀'⟩ : ∃ r₀ ∈ Ioo u s, u' < κ r₀ := by
    have h2 : ∀ᶠ r in 𝓝[Icc 0 s] s, u' < κ r := (hκ.cont s mss).eventually_const_lt hu'.2
    have h3 : ∀ᶠ r in 𝓝[<] s, u' < κ r :=
      h2.filter_mono (by rw [← nhdsWithin_Ioo_eq_nhdsLT hs.1]; exact nhdsWithin_mono _ Ioo_subset_Icc_self)
    obtain ⟨r, h4, h5⟩ := (h3.and (Ioo_mem_nhdsLT hu.2)).exists
    exact ⟨r, h5, h4⟩
  have hr0 : 0 < r₀ := hu.1.trans hr₀.1
  have sub0 : Icc r₀ s ⊆ Icc 0 s := Icc_subset_Icc_left hr0.le
  have subA : Icc r₀ s ⊆ Icc u v := Icc_subset_Icc hr₀.1.le hv.1.le
  have kI : MapsTo κ (Icc r₀ s) (Icc u' v') := fun r hr =>
    ⟨hr₀'.le.trans (hκ.mono.monotoneOn ⟨hr0.le, hr₀.2.le⟩ (sub0 hr) hr.1), (hκ.mono.monotoneOn (sub0 hr) mss hr.2).trans hv'.1.le⟩
  obtain ⟨R, cR, mR, hR, -⟩ := inv_clk hr₀.2.le (A.cont.mono subA) (A.mono.mono subA)
  have hms : MapsTo R (Icc (σ r₀) (σ s)) (Icc r₀ s) := fun r hr => (hR r hr).1
  have a0 : 0 < σ r₀ := σu.trans (A.mono ⟨le_rfl, huv⟩ (subA ⟨le_rfl, hr₀.2.le⟩) hr₀.1)
  have am : σ r₀ < σ s := A.mono (subA ⟨le_rfl, hr₀.2.le⟩) (subA ⟨hr₀.2.le, le_rfl⟩) hr₀.2
  have Rs : R (σ s) = s := by
    have h1 := hR (σ s) ⟨am.le, le_rfl⟩
    exact A.mono.injOn (subA h1.1) (subA ⟨hr₀.2.le, le_rfl⟩) h1.2
  obtain ⟨m', hm', τ, τ0, cτ, mτ, eτ⟩ := hP p p' (σ r₀) (σ s) (σ' ∘ κ ∘ R) a0 am (A.mem s (subA ⟨hr₀.2.le, le_rfl⟩)).1.2
    (A'.cont.comp ((hκ.cont.mono sub0).comp cR hms) (kI.comp hms)) (A'.mono.comp ((hκ.mono.mono sub0).comp mR hms) (kI.comp hms)) fun r hr => by
      have h1 := kI (hms hr)
      refine ⟨⟨σu'.trans_le (A'.mono.monotoneOn ⟨le_rfl, huv'⟩ h1 h1.1), (A'.mem _ h1).1.2⟩, ?_⟩
      show (cds (dual K) (ang e) q w h p').run (σ' (κ (R r))) = _
      rw [← (A'.mem _ h1).2, hκ.pos _ (sub0 (hms hr)), (A.mem _ (subA (hms hr))).2, (hR r hr).2]
  -- after `s`
  obtain ⟨s₁, hs₁, ρ, ρ0, cρ, mρ, hρ⟩ := meet_clk (ρ := σ) (σ := fun r => r) hv.1 hm'.1 (A.cont.mono (Icc_subset_Icc_left hu.2.le))
    (A.mono.mono (Icc_subset_Icc_left hu.2.le)) continuousOn_id (strictMono_id.strictMonoOn _) rfl
  have hσ : MapsTo σ (Icc s s₁) (Icc (σ s) m') := fun r hr => by
    have h1 := hρ r hr
    rw [← h1.2]; exact h1.1
  have sub1 : Icc s s₁ ⊆ Icc u v := Icc_subset_Icc hu.2.le hs₁.2
  have sub2 : Icc (κ s) v' ⊆ Icc u' v' := Icc_subset_Icc_left hu'.2.le
  obtain ⟨s', hs', κ', k1, k2, k3, k4⟩ := meet_clk (ρ := τ ∘ σ) (σ := σ') hs₁.1 hv'.1 (cτ.comp (A.cont.mono sub1) hσ) (mτ.comp (A.mono.mono sub1) hσ)
    (A'.cont.mono sub2) (A'.mono.mono sub2) (by show τ (σ s) = _; rw [τ0]; show σ' (κ (R (σ s))) = _; rw [Rs])
  refine ⟨s', hs'.1, κ', k1, ((k4 s' ⟨hs'.1.le, le_rfl⟩).1.2).trans hv'.2.le, k2, k3, fun r hr => ?_⟩
  have h1 := k4 r hr
  have hr' : r ∈ Icc s s₁ := ⟨hr.1, hr.2.trans hs'.2⟩
  refine pt_ij ?_
  rw [(A'.mem _ (sub2 h1.1)).2, h1.2, (A.mem r (sub1 hr')).2]
  exact (eτ _ (hσ hr')).2

/-- **A path does not go on after the end of a flow path.** -/
theorem end_stop (hF : Flo K S q w h x e β T) (hF' : Flow K S q w h x e β' T') {s : ℝ} (hs : s ∈ Ioo 0 T) (h0 : κ 0 = 0) (hκ : Fol β β' 0 s κ) (hT : κ s = T') : False := by
  have mss : s ∈ Icc 0 s := ⟨hs.1.le, le_rfl⟩
  have e0 : β' T' = β s := hT ▸ hκ.pos s mss
  have hz : (β s).im = 0 := e0 ▸ hF'.last.1
  obtain ⟨O, hO, hO'⟩ := hF'.stopL
  obtain ⟨O', hP, hP'⟩ := hF'.stopE
  obtain ⟨r₀, hr₀, s₁, ρ₁, X, g, f, α, C, ⟨hlt, t₁, ht₁, σ, σ0, σ1, R⟩ | ⟨rfl, -⟩⟩ := hF.con s hs hz (O ∩ O') (inter_mem (e0 ▸ hO) (e0 ▸ hP))
  · have hr₀' : r₀ ∈ Icc 0 s := Ioc_subset_Icc_self hr₀
    have Cb : Cap K S h e β r₀ O' s₁ ρ₁ X g f α := { C with near := fun z hz => (C.near hz).2 }
    have hσ : MapsTo σ (Icc 0 t₁) (Icc 0 s) := fun u hu => by
      have h1 := R.mono.monotoneOn ⟨le_rfl, ht₁.1.le⟩ hu hu.1
      have h2 := R.mono.monotoneOn hu ⟨ht₁.1.le, le_rfl⟩ hu.2
      rw [σ0] at h1; rw [σ1] at h2; exact ⟨hr₀.1.le.trans h1, h2⟩
    exact hP' (κ r₀) ⟨h0 ▸ hκ.mono ⟨le_rfl, hs.1.le⟩ hr₀' hr₀.1, hT ▸ hκ.mono hr₀' mss hlt⟩ _ _ _ _ _ _ (cap_tr hκ h0 hr₀' Cb) t₁ ht₁ (κ ∘ σ)
      (by simp only [Function.comp_apply, σ0]) (by simp only [Function.comp_apply, σ1, hT]) ⟨hκ.cont.comp R.cont hσ, hκ.mono.comp R.mono hσ, fun u hu => by
        obtain ⟨z, h1, h2, h3⟩ := R.along u hu
        exact ⟨z, h1, h2, h3.trans (hκ.pos _ (hσ hu)).symm⟩⟩
  · exact hO' _ _ _ _ _ _ (hT ▸ cap_tr hκ h0 mss { C with near := fun z hz => (C.near hz).1 })

/-- **Each path is a part of the flow path.** -/
theorem flo_in (hP : Pers K q w h e) (hL : LateGo K S h e) (hn : ∃ p : Ix q w, q p.1.1 = x) (hF : Flow K S q w h x e β T) (hF' : Flo K S q w h x e β' T') :
    ∃ s ∈ Ioc 0 T, ∃ κ, κ 0 = 0 ∧ κ s = T' ∧ Fol β β' 0 s κ := by
  by_contra hno
  -- the start
  obtain ⟨t₀, ht₀, κ₀, k0, kT, k⟩ : ∃ t ∈ Ioo 0 T, ∃ κ, κ 0 = 0 ∧ κ t ≤ T' ∧ Fol β β' 0 t κ := by
    obtain ⟨p, hp⟩ := hn
    obtain ⟨t₁, ht₁, σ, σ0, A⟩ := hF.ini p hp
    obtain ⟨t₂, ht₂, σ', σ0', A'⟩ := hF'.ini p hp
    obtain ⟨s', hs', κ, k0, kc, km, kk⟩ := meet_clk ht₁.1 ht₂.1 A.cont A.mono A'.cont A'.mono (σ0.trans σ0'.symm)
    refine ⟨s', ⟨hs'.1, hs'.2.trans_lt ht₁.2⟩, κ, k0, (kk s' ⟨hs'.1.le, le_rfl⟩).1.2.trans ht₂.2.le, kc, km, fun r hr => ?_⟩
    have h1 := kk r hr
    exact pt_ij (by rw [(A'.mem _ h1.1).2, h1.2, (A.mem r ⟨hr.1, hr.2.trans hs'.2⟩).2])
  -- all times
  set A : Set ℝ := {t | t ∈ Ico t₀ T ∧ ∃ κ, EqOn κ κ₀ (Icc 0 t₀) ∧ κ t ≤ T' ∧ Fol β β' 0 t κ} with hAd
  have t0A : t₀ ∈ A := ⟨⟨le_rfl, ht₀.2⟩, κ₀, fun _ _ => rfl, kT, k⟩
  have bA : BddAbove A := ⟨T, fun t ht => ht.1.2.le⟩
  have step : ∀ s ∈ A, ∃ s' ∈ A, s < s' := by
    rintro s ⟨hs, κ, e1, h1, h2⟩
    have h0 : κ 0 = 0 := (e1 ⟨le_rfl, ht₀.1.le⟩).trans k0
    have hs' : s ∈ Ioo 0 T := ⟨ht₀.1.trans_le hs.1, hs.2⟩
    have h1' : κ s < T' := h1.lt_of_ne fun h => hno ⟨s, ⟨hs'.1, hs'.2.le⟩, κ, h0, h, h2⟩
    obtain ⟨s₁, h3, κ', h4, h5, h6⟩ : ∃ s₁ > s, ∃ κ', κ' s = κ s ∧ κ' s₁ ≤ T' ∧ Fol β β' s s₁ κ' := by
      rcases hF.mem s ⟨hs'.1.le, hs.2⟩ with hz | ⟨hz, -⟩
      · exact in_go hP hF.toFlo hF' hs' hz h0 h2 h1'
      · exact cont_go hL hF.toFlo hF' hs' hz h0 h2 h1'
    obtain ⟨s₂, h7, h8⟩ := exists_between (lt_min h3 hs.2)
    have h9 : s₂ ≤ s₁ := h8.le.trans (min_le_left _ _)
    obtain ⟨ρ, r1, r2, r3⟩ := fol_join h2 (h6.mono' le_rfl h9) h4 hs'.1.le h7.le
    exact ⟨s₂, ⟨⟨hs.1.trans h7.le, h8.trans_le (min_le_right _ _)⟩, ρ, fun r hr => (r1 ⟨hr.1, hr.2.trans hs.1⟩).trans (e1 hr),
      r2.le.trans ((h6.mono.monotoneOn ⟨h7.le, h9⟩ ⟨h3.le, le_rfl⟩ h9).trans h5), r3⟩, h7⟩
  have hi : ∀ t ∈ Ico t₀ T, ∃ d > t, InjOn β (Icc t d) := fun t ht => hF.loc t ⟨ht₀.1.trans_le ht.1, ht.2⟩
  have down : ∀ {t}, t ∈ A → ∀ s ∈ Icc t₀ t, s ∈ A := by
    rintro t ⟨ht, κ, e1, h1, h2⟩ s hs
    exact ⟨⟨hs.1, hs.2.trans_lt ht.2⟩, κ, e1, (h2.mono.monotoneOn ⟨ht₀.1.le.trans hs.1, hs.2⟩ ⟨ht₀.1.le.trans ht.1, le_rfl⟩ hs.2).trans h1, h2.mono' le_rfl hs.2⟩
  have lim : ∀ s, t₀ < s → s ≤ T → s ≤ sSup A → ∃ κ, EqOn κ κ₀ (Icc 0 t₀) ∧ κ s ≤ T' ∧ Fol β β' 0 s κ := fun s h1 h2 h3 =>
    fol_lim ht₀.1 h1 (k0.symm ▸ hF'.cont) (hF.cont.mono (Icc_subset_Icc_right h2)) (fun t ht => hi t ⟨ht.1, ht.2.trans_le h2⟩) fun t ht => by
      obtain ⟨t', ht', h4⟩ := exists_lt_of_lt_csSup ⟨t₀, t0A⟩ (ht.2.trans_le h3)
      exact (down ht' t ⟨ht.1.le, h4.le⟩).2
  obtain ⟨s₁, hs₁, h1⟩ := step t₀ t0A
  have h2 : t₀ < sSup A := h1.trans_le (le_csSup bA hs₁)
  have h3 : sSup A = T := by
    refine le_antisymm (csSup_le ⟨t₀, t0A⟩ fun t ht => ht.1.2.le) (not_lt.1 fun h3 => ?_)
    obtain ⟨s', hs', h4⟩ := step (sSup A) ⟨⟨h2.le, h3⟩, lim _ h2 h3.le le_rfl⟩
    exact absurd (le_csSup bA hs') (not_le.2 h4)
  obtain ⟨κ, e1, h4, h5⟩ := lim T ht₀.2 le_rfl h3.ge
  have h0 : κ 0 = 0 := (e1 ⟨le_rfl, ht₀.1.le⟩).trans k0
  have h6 : κ T < T' := h4.lt_of_ne fun h => hno ⟨T, ⟨hF.pos, le_rfl⟩, κ, h0, h, h5⟩
  -- the second path does not go on
  have mT : T ∈ Icc 0 T := ⟨hF.pos.le, le_rfl⟩
  obtain ⟨V, V0, Vl, hV⟩ := fol_inv h5 h0 hF.pos.le
  exact end_stop hF' hF ⟨h0 ▸ h5.mono ⟨le_rfl, hF.pos.le⟩ mT hF.pos, h6⟩ V0 hV (Vl T mT)

/-- **A flow path is unique.** -/
theorem flow_uniq (hP : Pers K q w h e) (hL : LateGo K S h e) (hn : ∃ p : Ix q w, q p.1.1 = x) (hF : Flow K S q w h x e β T) (hF' : Flow K S q w h x e β' T') :
    ∃ κ, κ 0 = 0 ∧ κ T = T' ∧ Fol β β' 0 T κ := by
  obtain ⟨s, hs, κ, h0, h1, h2⟩ := flo_in hP hL hn hF hF'.toFlo
  rcases hs.2.lt_or_eq with h | rfl
  · exact (end_stop hF.toFlo hF' ⟨hs.1, h⟩ h0 h2 h1).elim
  · exact ⟨κ, h0, h1, h2⟩

end IGBlueprint.Lib.N53_1Fin
