import IGBlueprint.Lib.N63_3FinCSea
import IGBlueprint.Lib.N62_8FinDetCut

/-!
# Node 63.3: the cap of 36.1 at a landing, in the half-plane

The curve `Z` of the half-plane comes at the time `1` to the point `x₀` of the line for the first time, along the ray `C`. `Cpd`: a record cap in the coordinate `T` of
the half-plane. Its foot is `x₀`, one flat side lies on the line, on the side `c` of `x₀`, the other flat side lies on `Z`, and the rest is off `Z`.
**`exists_cpd`**: the caps of 36.1 give one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (IsPath Twin LocArc)
open IGBlueprint.Lib.N62_8Fin

/-- A cap at the landing, read in the half-plane. -/
structure Cpd (Z : ℝ → ℂ) (x₀ : ℝ) (c : Side) (F : SphereMap) (t' : ℝ) (R : RecordCap) (T : ℂ → ℂ) : Prop where
  at_ : R.incoming = t'
  foot : T 0 = x₀
  cont : ContinuousOn T (closure (halfDisk 2))
  inj : InjOn T (closure (halfDisk 2))
  diff : DifferentiableOn ℂ T (halfDisk 2)
  up : MapsTo T (halfDisk 2) H
  coord : ∀ z ∈ closure (halfDisk 2), 0 ≤ (T z).im ∧ F (pt (T z)) = pt (R.chart.f z)
  wall : ∀ y ∈ c.ray, |y| ≤ 2 → (T (y : ℝ)).im = 0 ∧ c.sign * x₀ < c.sign * (T (y : ℝ)).re
  arc : ∀ y ∈ c.opp.ray, |y| ≤ 2 → ∃ r ∈ Icc (0 : ℝ) 1, T (y : ℝ) = Z r
  off : ∀ z ∈ halfDisk 2, ∀ r ∈ Icc (0 : ℝ) 1, T z ≠ Z r

variable {k x₀ s' t' q s₀ : ℝ} {U O : Window} {d : Receiver} {A C : Passage} {S : Set Sample} {Z : ℝ → ℂ} {h : Fld U} {σ : ℝ → ℝ}

/-- **The cap at a landing.** -/
theorem exists_cpd (hR : Rcn U d A x₀ s') (hi : InjOn d.F (closure half)) (hfr : A.freshAt C s' t') (hAO : A.pos s' ∈ points O)
    (hC : IsPath C) (hD : ∃ D, A.signed C k s' t' d.s.opp D)
    (hV : ∀ V ≤ O, A.clearSide s' d.s.opp V → ∀ N ∈ 𝓝 s', ∃ R : RecordCap, R.incident V A C s' t' d.s.opp ∧ Lands R A C ∧ WallIn R A d.s.opp N ∧
      (R.segment C, R.incidentField k C (restrictField V (restrictField O h))) ∈ testOf S (Word.one d.s 0 q))
    (hZ : ContinuousOn Z (Icc 0 1)) (hZH : ∀ r ∈ Ico (0 : ℝ) 1, Z r ∈ H) (hZ1 : Z 1 = x₀) (hs₀ : s₀ ∈ Ico (0 : ℝ) 1) (hσt : σ 1 = t')
    (c1 : ContinuousOn σ (Icc s₀ 1)) (c2 : StrictMonoOn σ (Icc s₀ 1)) (c3 : ∀ r ∈ Icc s₀ 1, σ r ∈ C.I ∧ d.F (pt (Z r)) = pt (C.pos (σ r))) :
    ∃ V ≤ O, ∃ (R : RecordCap) (T : ℂ → ℂ), R.incident V A C s' t' d.s.opp ∧
      (R.segment C, R.incidentField k C (restrictField V (restrictField O h))) ∈ testOf S (Word.one d.s 0 q) ∧ Cpd Z x₀ d.s d.F t' R T := by
  obtain ⟨D, -, f, hf, -, -⟩ := hD
  obtain ⟨r₁, hr₁, L, ρ, hS⟩ := seat_rcn hR one_pos
  have h1I : (1 : ℝ) ∈ Icc s₀ 1 := ⟨hs₀.2.le, le_rfl⟩
  have h0I : s₀ ∈ Icc s₀ 1 := ⟨le_rfl, hs₀.2.le⟩
  have hZ0 : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ (Z r).im := fun r hr => by
    rcases hr.2.lt_or_eq with h | h
    · exact le_of_lt (hZH r ⟨hr.1, h⟩)
    · rw [h, hZ1]; simp
  have hσ0 : σ s₀ < t' := hσt ▸ c2 h0I h1I hs₀.2
  obtain ⟨r', hr'⟩ := exists_lnm (Z := Z) (σ := σ) hfr hS (hZ.mono (Icc_subset_Icc_right hs₀.2.le)) (fun r hr e => by
    have h1 : 0 < (Z r).im := hZH r ⟨hr.1, hr.2.trans_lt hs₀.2⟩
    rw [e] at h1; simp at h1) hσ0
  -- the same visits
  have hseat : ∀ z ∈ base r₁, d.F (pt ((x₀ : ℂ) + z)) = pt (seat d x₀ z) := fun z hz => F_eq hR.maps (hS.rim z hz)
  have hsame : ∀ r ∈ Icc s₀ 1, ∀ z ∈ base r₁, C.pos (σ r) = seat d x₀ z → Z r = (x₀ : ℂ) + z := fun r hr z hz e => by
    refine pt_inj (hi (N4_5.pt_mem_closure_half (hZ0 r ⟨hs₀.1.trans hr.1, hr.2⟩)) (N4_5.pt_mem_closure_half (by simpa using hz.1)) ?_)
    rw [(c3 r hr).2, e, hseat z hz]
  -- the window
  have hWo : IsOpen (points O ∩ seat d x₀ '' halfDisk r') := O.isOpen.inter (seat_open hS hr'.lt.le)
  let V : Window := ⟨points O ∩ seat d x₀ '' halfDisk r', hWo⟩
  have hVO : V ≤ O := fun z hz => hz.1
  have hclr : A.clearSide s' d.s.opp V := by
    refine ⟨f, hf, ?_⟩
    filter_upwards [clear_disc hS hf hr'.pos hr'.lt.le, O.isOpen.mem_nhds hAO] with z h1 h2 h3
    exact ⟨h2, h1 h3⟩
  obtain ⟨R, i1, i2, i3, i4⟩ := hV V hVO hclr _ (N62_8Fin.wall_nhds hS)
  have hi0 := i1
  obtain ⟨j1, -, j3, ⟨e1, e2, -, -⟩, jA, jC, ⟨x, y, ⟨-, f1, f2, f3, -, f4, f5, -⟩, -⟩, ⟨u, hu, v, hv, -, hvi, hdis, -, harc⟩,
    -, -⟩ := hi0
  rw [j1] at f1 f2 f3
  obtain ⟨P, hB⟩ := exists_back hS hr'.lt f1 f3 (j3.trans fun z hz => hz.2)
  have hopp : d.s.opp.opp = d.s := by cases d.s <;> rfl
  have hPb : ∀ z ∈ closure (halfDisk 2), P z ∈ base r₁ := fun z hz => lid_base hr'.lt (hB.mem z hz)
  have hPi : InjOn P (closure (halfDisk 2)) := fun z hz z' hz' he => f2 hz hz' (by rw [← hB.eq z hz, ← hB.eq z' hz', he])
  have h0m : (0 : ℂ) ∈ closure (halfDisk 2) := N36_1Fin.zero_mem_cap
  have hrm : ∀ x : ℝ, |x| ≤ 2 → (x : ℂ) ∈ closure (halfDisk 2) := fun x hx => N36_1Fin.real_mem_cap (abs_le.1 hx)
  -- the wall
  have hwall : ∀ x ∈ d.s.ray, |x| ≤ 2 → (P (x : ℝ)).im = 0 := fun x hx hx2 => by
    obtain ⟨_, ⟨p, hp, rfl⟩, he⟩ := i3 ⟨_, ⟨x, ⟨by rw [hopp]; exact hx, abs_le.1 hx2⟩, rfl⟩, rfl⟩
    rw [← hB.eq _ (hrm x hx2), ← (hS.chart.mem p hp).2] at he
    rw [← hS.chart.inj (real_mem_base hp) (hPb _ (hrm x hx2)) he, Complex.ofReal_im]
  have h0im : (P 0).im = 0 := by
    have h1 : Tendsto (fun x : ℝ => (P (x : ℝ)).im) (𝓝[d.s.ray ∩ Icc (-2) 2] 0) (𝓝 (P 0).im) := by
      have h2 : ContinuousOn (fun x : ℝ => (P (x : ℝ)).im) (Icc (-2) 2) := Complex.continuous_im.comp_continuousOn
        (hB.cont.comp Complex.continuous_ofReal.continuousOn fun x hx => hrm x (abs_le.2 hx))
      have h3 := h2 0 ⟨by norm_num, by norm_num⟩
      rw [ContinuousWithinAt, Complex.ofReal_zero] at h3
      exact h3.mono_left (nhdsWithin_mono _ inter_subset_right)
    have h4 : (𝓝[d.s.ray ∩ Icc (-2) 2] (0 : ℝ)).NeBot := by
      rw [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num)))]
      cases d.s
      · rw [show Side.left.ray = Iio (0 : ℝ) by ext x; simp [Side.ray, Side.sign]]; infer_instance
      · rw [show Side.right.ray = Ioi (0 : ℝ) by ext x; simp [Side.ray, Side.sign]]; infer_instance
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx using (hwall x hx.1 (abs_le.2 hx.2)).symm
  -- the time of the start
  have hiI : R.incoming ∈ C.I := jC ⟨le_rfl, (e2.1.trans e2.2.le)⟩
  have hiv : ∀ {u : ℝ}, u ∈ C.I → u ≤ t' → ∀ z ∈ closure (halfDisk 2), C.pos u = R.chart.f z →
      ∃ r ∈ Ioc s₀ 1, σ r = u ∧ Z r = (x₀ : ℂ) + P z := fun {u} hu hut z hz he => by
    rw [← hB.eq z hz] at he
    have h1 := hr'.late _ (hB.mem z hz) u hu he
    obtain ⟨r, hr, h2⟩ := intermediate_value_Icc hs₀.2.le c1 ⟨h1.le, by rw [hσt]; exact hut⟩
    refine ⟨r, ⟨lt_of_le_of_ne hr.1 fun h3 => ?_, hr.2⟩, h2, hsame r hr _ (hPb z hz) (by rw [h2, he])⟩
    rw [h3, h2] at h1; exact lt_irrefl _ h1
  obtain ⟨t₁, ht₁, hσ₁, hst₁⟩ := hiv hiI e2.1 0 h0m f5.symm
  have ht11 : t₁ = 1 := by
    by_contra hne
    have h1 : 0 < (Z t₁).im := hZH t₁ ⟨hs₀.1.trans ht₁.1.le, lt_of_le_of_ne ht₁.2 hne⟩
    rw [hst₁] at h1; simp [h0im] at h1
  subst ht11
  have hP0 : P 0 = 0 := by rw [hZ1] at hst₁; simpa using hst₁.symm
  have hin : R.incoming = t' := by rw [← hσ₁, hσt]
  have hTc : ContinuousOn (fun z => (x₀ : ℂ) + P z) (closure (halfDisk 2)) := continuousOn_const.add hB.cont
  have hTi : InjOn (fun z => (x₀ : ℂ) + P z) (closure (halfDisk 2)) := fun z hz z' hz' he => hPi hz hz' (add_left_cancel he)
  have hTd : DifferentiableOn ℂ (fun z => (x₀ : ℂ) + P z) (halfDisk 2) := (differentiableOn_const _).add hB.diff
  have hTu : MapsTo (fun z => (x₀ : ℂ) + P z) (halfDisk 2) H := fun z hz => by
    have h1 : 0 < (P z).im := (hB.up hz).1
    show 0 < ((x₀ : ℂ) + P z).im; simpa using h1
  have hTw : ∀ x ∈ d.s.ray, |x| ≤ 2 → ((x₀ : ℂ) + P (x : ℝ)).im = 0 := fun x hx hx2 => by
    simpa using hwall x hx hx2
  have hgr := grows (s := d.s) hTc hTd hTu (hTi.mono subset_closure) hTw
  refine ⟨V, hVO, R, fun z => (x₀ : ℂ) + P z, i1, i4, hin, by simp only [hP0, add_zero], hTc, hTi, hTd, hTu, fun z hz => ⟨by simpa using (hPb z hz).1, ?_⟩,
    fun x hx hx2 => ⟨hTw x hx hx2, ?_⟩, fun x hx hx2 => ?_, fun z hz r hr he => ?_⟩
  · rw [hseat _ (hPb z hz), hB.eq z hz]
  · have h1 := hgr x hx hx2
    rw [hP0] at h1; simpa using h1
  · obtain ⟨m, hm, he⟩ := harc ⟨_, ⟨x, ⟨hx, abs_le.1 hx2⟩, rfl⟩, rfl⟩
    have hmI : m ∈ C.I := hC.ord.out hv hiI ⟨hm.1, hm.2.le⟩
    obtain ⟨r, hr, -, h2⟩ := hiv hmI (hm.2.le.trans e2.1) _ (hrm x hx2) he
    exact ⟨r, ⟨hs₀.1.trans hr.1.le, hr.2⟩, h2.symm⟩
  · have hzc := subset_closure hz
    rcases le_total r s₀ with h1 | h1
    · exact hr'.off _ ⟨hr.1, h1⟩ _ (hB.mem z hzc) he.symm
    · have hI : r ∈ Icc s₀ 1 := ⟨h1, hr.2⟩
      have h2 := (c3 r hI).2
      rw [← he, hseat _ (hPb z hzc), hB.eq z hzc] at h2
      refine Set.disjoint_left.1 hdis ⟨z, hz, rfl⟩ (Or.inr ⟨_, ⟨(c3 r hI).1, ?_⟩, (pt_inj h2).symm⟩)
      show σ r ≤ R.incoming
      rw [← hσ₁]; exact c2.monotoneOn hI h1I hr.2

end IGBlueprint.Lib.N63_3Fin
