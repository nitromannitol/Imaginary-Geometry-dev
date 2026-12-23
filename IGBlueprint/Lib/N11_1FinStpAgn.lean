import IGBlueprint.Lib.N11_1FinStpGlue

/-! # Node 11.1, `Step`: the part `Again`

After the landing at a common point the restarted experiments form a twin with fewer separators, and the agreement of
the restarted curves gives the agreement of the curves. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Complex
open scoped NNReal ENNReal
open InteractingSLE hiding isMapOut_mapOut
open InteractingSLE.ConformalImage InteractingSLE.Sec7 InteractingSLE.HalfPlaneSep
open QuantumZipper (H Hbar)
open scoped Classical
open IGBlueprint.Lib.N4_1Chain

namespace IGBlueprint.Lib.N11_1FinStpLeg

open IGBlueprint.Lib.N11_1FinDefs IGBlueprint.Lib.N11_1FinOne IGBlueprint.Lib.N11_1FinStpBase
open IGBlueprint.Lib.N11_1FinStpHull IGBlueprint.Lib.N11_1FinStpRim IGBlueprint.Lib.N11_1FinStpDefs
open IGBlueprint.Lib.N11_1FinStpHit

variable {k : ℝ} {s : Twin} {A B : Bool → Stage} {Θ : Bool → ℝ≥0} {P : Set ℂ} {l r x : ℝ}

namespace Ctx

variable (h : Ctx k s A Θ P l r x)
include h

/-- The common trace on the other side. -/
theorem other {t : Bool} {z : ℂ} (hz : z ∈ s.dom) (hz' : s.E t z ∈ (A t).track (Θ t)) :
    s.E (!t) z ∈ (A (!t)).track (Θ (!t)) := (h.mem_iff hz).1 ((h.mem_iff hz).2 hz')

/-- **The agreement of the restarted curves gives the agreement of the curves.** -/
theorem covers (t : Bool) (hR : ∀ t, RestartOf (A t) (Θ t) (B t))
    (hf : (twin s A Θ P l r x).follows t (B t) (B (!t))) : Covers s t (A t) (A (!t)) := by
  intro S hS hin
  -- the part up to the landing
  have h0 : ∀ u ≤ S, u ≤ Θ t → ∃ z ∈ s.dom, s.E t z = (A t).η u ∧ s.E (!t) z ∈ (A (!t)).track (Θ (!t)) :=
    fun u hu hu' => by
      obtain ⟨z, hz, hze⟩ := hin ⟨u, ⟨zero_le, hu⟩, rfl⟩
      exact ⟨z, hz, hze, h.other hz (hze ▸ ⟨u, ⟨zero_le, hu'⟩, rfl⟩)⟩
  rcases le_or_gt S (Θ t) with hST | hST
  · exact ⟨Θ (!t), (h.lands (!t)).lt, fun u hu => h0 u hu (hu.trans hST)⟩
  obtain ⟨S', rfl⟩ : ∃ S', S = Θ t + S' := ⟨S - Θ t, (add_tsub_cancel_of_le hST.le).symm⟩
  have hS' : (S' : ℝ≥0∞) < (B t).life := by
    rw [(hR t).life]
    exact lt_tsub_iff_left.2 (by exact_mod_cast hS)
  obtain ⟨φ, -, hφm, -, hφl, hφ⟩ := hf S' hS' (h.stays (hR t) hS hin)
  have hr : ((Θ (!t) + φ S' : ℝ≥0) : ℝ≥0∞) < (A (!t)).life := by
    rw [(hR (!t)).life] at hφl
    exact_mod_cast lt_tsub_iff_left.1 hφl
  have htr : (A (!t)).track (Θ (!t)) ⊆ (A (!t)).track (Θ (!t) + φ S') :=
    image_mono (Icc_subset_Icc_right le_self_add)
  obtain ⟨z, hzc, hz⟩ := exists_path h.ok (h.nice t) hin
  refine ⟨_, hr, fun u hu => ?_⟩
  rcases le_or_gt u (Θ t) with hu' | hu'
  · obtain ⟨y, h1, h2, h3⟩ := h0 u hu hu'
    exact ⟨y, h1, h2, htr h3⟩
  obtain ⟨v, rfl⟩ : ∃ v, u = Θ t + v := ⟨u - Θ t, (add_tsub_cancel_of_le hu'.le).symm⟩
  have hv0 : 0 < v := pos_of_lt_add_right hu'
  have hvS : v ≤ S' := le_of_add_le_add_left hu
  refine ⟨_, (hz _ hu).1, (hz _ hu).2, ?_⟩
  -- the interior times
  set V : Set ℝ≥0 := {u | u < v ∧ (B t).η u ∈ H} with hV
  have hne : (𝓝[V] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (int_below (hR t).gen hv0 (lt_of_le_of_lt (by exact_mod_cast hvS) hS'))
  have hcl : IsClosed ((A (!t)).track (Θ (!t) + φ S')) := (isCompact_Icc.image (h.nice (!t)).cont).isClosed
  have hlim : Tendsto (fun u => s.E (!t) (z (Θ t + u))) (𝓝[V] v) (𝓝 (s.E (!t) (z (Θ t + v)))) := by
    refine ((contE h.ok _ (hz _ hu).1).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · refine ((hzc (Θ t + v) ⟨zero_le, hu⟩).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact ((continuous_const.add continuous_id).tendsto v).mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun u hu => ⟨zero_le, add_le_add_right (hu.1.le.trans hvS) _⟩
    · exact eventually_nhdsWithin_of_forall fun u hu => (hz _ (add_le_add_right (hu.1.le.trans hvS) _)).1
  refine hcl.mem_of_tendsto hlim (eventually_nhdsWithin_of_forall fun u hu => ?_)
  have huS : u ≤ S' := hu.1.le.trans hvS
  obtain ⟨w, hw, hw1, hw2⟩ := hφ u huS
  obtain ⟨hwH, h1⟩ := h.point (hR t) hw hu.2 hw1
  have h2 : (B (!t)).η (φ u) ∈ H := by
    rw [← hw2, E_up (s := twin s A Θ P l r x) hwH]
    exact h.twin_ok.maps _ hwH
  obtain ⟨-, h3⟩ := h.point (hR (!t)) hw h2 hw2
  have h4 := hz _ (add_le_add_right huS (Θ t))
  have h5 := h.inv_mem hwH
  rw [injE h.ok h4.1 (Or.inl h5.1) (h4.2.trans h1), ← h3]
  exact ⟨_, ⟨zero_le, add_le_add_right (hφm.monotoneOn ⟨zero_le, huS⟩ ⟨zero_le, le_rfl⟩ huS) _⟩, rfl⟩

end Ctx

/-- The stages and the times of a meeting. -/
def pair {α : Type*} (a b : α) (t : Bool) : α := if t then b else a

/-- The common trace of a meeting. -/
def tr (s : Twin) (a : Stage) (τ : ℝ≥0) : Set ℂ := {z ∈ s.dom | s.E false z ∈ a.track τ}

theorem lands_sub {t : Bool} {a : Stage} {τ : ℝ≥0} (hl : Lands s t a τ x) : a.track τ ⊆ s.E t '' s.dom := by
  rintro _ ⟨u, hu, rfl⟩
  rcases hu.2.lt_or_eq with h1 | rfl
  · exact image_mono first_dom (hl.before u h1)
  · exact ⟨x, Or.inr ⟨x, hl.mem, rfl⟩, by rw [E_real, hl.hit]⟩

theorem exists_ctx (hs : s.Ok k) {a b : Stage} {τ σ : ℝ≥0} (ha : Nice k (s.w false) a) (hb : Nice k (s.w true) b)
    (hm : Meets s a b τ σ x) : ∃ l r, Ctx k s (pair a b) (pair τ σ) (tr s a τ) l r x := by
  have h1 := lands_sub hm.one
  have h2 := lands_sub hm.two
  have e1 : s.E false '' tr s a τ = a.track τ := by
    refine Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hz.2) fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := h1 hy
    exact ⟨z, ⟨hz, hy⟩, rfl⟩
  have e2 : s.E true '' tr s a τ = b.track σ := by
    refine Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact (hm.same z hz.1).1 hz.2) fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := h2 hy
    exact ⟨z, ⟨hz, (hm.same z hz).2 hy⟩, rfl⟩
  -- the trace is a path
  obtain ⟨z, hzc, hz⟩ := exists_path hs ha h1
  have e3 : tr s a τ = z '' Icc 0 τ := by
    ext y
    constructor
    · rintro ⟨hy, u, hu, hue⟩
      exact ⟨u, hu, injE hs (hz u hu.2).1 hy ((hz u hu.2).2.trans hue)⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(hz u hu.2).1, by rw [(hz u hu.2).2]; exact ⟨u, hu, rfl⟩⟩
  have h0 : (0 : ℂ) ∈ tr s a τ := ⟨zero_mem hs, by rw [E_zero hs]; exact ⟨0, ⟨le_rfl, zero_le⟩, ha.zero⟩⟩
  obtain ⟨l, r, hB⟩ := Blob.exist (P := tr s a τ) (e3 ▸ isCompact_Icc.image_of_continuousOn hzc)
    (e3 ▸ isPreconnected_Icc.image _ hzc) (fun y hy => dom_im hy.1) h0
  refine ⟨l, r, hs, ?_, ?_, ?_, fun y hy => hy.1, hB⟩
  · rintro (_ | _)
    · exact ha
    · exact hb
  · rintro (_ | _)
    · exact hm.one
    · exact hm.two
  · rintro (_ | _)
    · exact e1
    · exact e2

/-- **(B) The restarted experiments form a twin with fewer separators.** -/
theorem again : Again := by
  intro k s _ hs a b τ σ x ha hb hm
  obtain ⟨l, r, h⟩ := exists_ctx hs ha hb hm
  refine ⟨twin s (pair a b) (pair τ σ) (tr s a τ) l r x, h.twin_ok, h.twin_card,
    fun a₁ b₁ ha₁ hb₁ hm₁ h1 h2 => ?_⟩
  have het : a.track τ = a₁.track τ := image_congr fun u hu =>
    eta_eq ha.gen ha₁.gen h1 hm.one.lt.le hm₁.one.lt.le hu.2
  have hP : tr s a τ = tr s a₁ τ := by unfold tr; rw [het]
  have h₁ : Ctx k s (pair a₁ b₁) (pair τ σ) (tr s a τ) l r x := by
    obtain ⟨l', r', h'⟩ := exists_ctx hs ha₁ hb₁ hm₁
    rw [← hP] at h'
    exact ⟨hs, h'.nice, h'.lands, h'.tr, h'.sub, h.blob⟩
  obtain ⟨hw, htw⟩ := h.twin_congr h₁ (by
    rintro (_ | _)
    · exact h1
    · exact h2)
  refine ⟨hw false, hw true, fun g g' hg => ?_, fun a' b' ha' hb' hf hf' => ?_⟩
  · rw [htw]
    exact (h₁.twin_read false g).trans ((congrArg _ hg).trans (h₁.twin_read true g').symm)
  · rw [htw] at hf hf'
    have hR : ∀ t, RestartOf (pair a₁ b₁ t) (pair τ σ t) (pair a' b' t) := by
      rintro (_ | _)
      · exact ha'
      · exact hb'
    exact ⟨h₁.covers false hR hf, h₁.covers true hR hf'⟩

end IGBlueprint.Lib.N11_1FinStpLeg
