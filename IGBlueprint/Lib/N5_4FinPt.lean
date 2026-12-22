import IGBlueprint.Lib.N5_4FinSlit

/-!
# Node 5.4, unforced launch: which points are alive along the crosscut

* points off the curve and the pocket are alive at the landing time (`Slit.alive_out`);
* points off the curve are alive before the landing (`Slit.alive_lt`);
* the real points of the pocket are swallowed exactly at the landing (`Slit.swallow`);
* **in the chart at any time before the landing, every negative point is alive up to the landing**
  (`Slit.neg_alive`), so the pocket does not touch the negative axis there.
-/

set_option autoImplicit false
noncomputable section

open Set Metric Bornology Filter Topology Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N5_4Fin

open QuantumZipper (H Hbar IsForwardSol fwdHull fwdMap fwdMapInv)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE (RealSwallowAt)

/-- `z` is alive at time `T` under the flow of `W`. -/
def Alive (W : ℝ → ℝ) (z : ℂ) (T : ℝ) : Prop := ∃ v, IsForwardSol W z T v

theorem Alive.mono {W : ℝ → ℝ} {z : ℂ} {T t : ℝ} (h : Alive W z T) (h0 : 0 ≤ t) (ht : t ≤ T) :
    Alive W z t := h.imp fun _ hv => QuantumZipper.isForwardSol_restrict hv h0 ht

theorem Alive.notMem {W : ℝ → ℝ} (hW : Continuous W) {z : ℂ} {T : ℝ} (hT : 0 ≤ T)
    (h : Alive W z T) : z ∉ fwdHull W T := by
  intro hz
  obtain ⟨v, hv⟩ := h
  obtain ⟨δ, hδ, hl⟩ := InteractingSLE.exists_two_mul_le_norm_of_isForwardSol hT hv
  exact InteractingSLE.not_mem_fwdHull_of_isForwardSol hW hv hδ hl hz.1
    (by simpa using hδ) hz

theorem Alive.of_real {W : ℝ → ℝ} (hW : Continuous W) {x : ℝ} (hx : x ≠ W 0) {T : ℝ} (hT : 0 ≤ T)
    (h : (x : ℂ) ∉ closure (fwdHull W T)) : Alive W x T := by
  obtain ⟨r, hr, hd⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ h
  exact InteractingSLE.ZhanGT4.exists_isForwardSol_of_disjoint_ball_gen hW hx hT hr
    (Set.disjoint_left.2 fun z hz hzK => hd hz (subset_closure hzK))

theorem mem_H_or_real {z : ℂ} (hz : 0 ≤ z.im) : z ∈ H ∨ z = ((z.re : ℝ) : ℂ) := by
  rcases hz.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr (Complex.ext (by simp) (by simp [← h]))

namespace Slit

variable {U : ℝ → ℝ} {τ x₀ : ℝ} {η : ℝ → ℂ} {D : Set ℂ} (S : Slit U τ η x₀ D)
include S

theorem isCompact_img (s : ℝ) (hs : s ≤ τ) : IsCompact (η '' Icc 0 s) :=
  isCompact_Icc.image_of_continuousOn (S.cont.mono (Icc_subset_Icc_right hs))

theorem real_img {x : ℝ} (hx : (x : ℂ) ∈ η '' Icc 0 τ) : x = 0 ∨ x = x₀ := by
  obtain ⟨t, ht, e⟩ := hx
  rcases ht.1.eq_or_lt with h0 | h0
  · left; rw [← h0, S.zero] at e; exact_mod_cast e.symm
  rcases ht.2.eq_or_lt with h1 | h1
  · right; rw [h1, S.one] at e; exact_mod_cast e.symm
  · have h2 : 0 < (η t).im := S.mem ⟨h0, h1⟩
    rw [e] at h2; simp at h2

theorem zero_mem_img : (0 : ℂ) ∈ η '' Icc 0 τ := ⟨0, ⟨le_rfl, S.hτ.le⟩, S.zero⟩
theorem one_mem_img : (x₀ : ℂ) ∈ η '' Icc 0 τ := ⟨τ, ⟨S.hτ.le, le_rfl⟩, S.one⟩

theorem hull_subset : fwdHull U τ ⊆ η '' Icc 0 τ ∪ D := by
  rw [S.hull_end]
  exact union_subset_union (image_mono Ioo_subset_Icc_self) inter_subset_left

theorem isClosed_cl : IsClosed (η '' Icc 0 τ ∪ closure D) :=
  (S.isCompact_img τ le_rfl).isClosed.union isClosed_closure

/-- Points off the closed pocket are alive at the landing time. -/
theorem alive_out {z : ℂ} (hz : 0 ≤ z.im) (hD : z ∉ D) (hη : z ∉ η '' Icc 0 τ) : Alive U z τ := by
  rcases mem_H_or_real hz with hH | hr
  · exact QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull S.hτ.le hH fun h =>
      (S.hull_subset h).elim hη hD
  · rw [hr] at hD hη ⊢
    refine Alive.of_real S.hU ?_ S.hτ.le fun h => ?_
    · rw [S.hU0]
      intro h0
      rw [h0] at hη
      exact hη (by simpa using S.zero_mem_img)
    · have h1 := closure_minimal (S.hull_subset.trans (union_subset_union_right _ subset_closure))
        S.isClosed_cl h
      rcases h1 with h1 | h1
      · exact hη h1
      · exact (S.hDcl _ h1 (by simp)).elim hD hη

/-- Points off the curve are alive before the landing. -/
theorem alive_lt {z : ℂ} {s : ℝ} (hs : s ∈ Ico 0 τ) (hz : 0 ≤ z.im) (hη : z ∉ η '' Icc 0 s) :
    Alive U z s := by
  have hsub : fwdHull U s ⊆ η '' Icc 0 s := by
    rw [S.hull s hs]; exact image_mono Ioc_subset_Icc_self
  rcases mem_H_or_real hz with hH | hr
  · exact QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull hs.1 hH fun h => hη (hsub h)
  · rw [hr] at hη ⊢
    refine Alive.of_real S.hU ?_ hs.1 fun h => ?_
    · rw [S.hU0]
      intro h0
      rw [h0] at hη
      exact hη ⟨0, ⟨le_rfl, hs.1⟩, by simpa using S.zero⟩
    · exact hη (closure_minimal hsub (S.isCompact_img s hs.2.le).isClosed h)

theorem notMem_img_of_mem {z : ℂ} (hz : z ∈ D) {s : ℝ} (hs : s ≤ τ) : z ∉ η '' Icc 0 s := fun h =>
  Set.disjoint_left.1 S.hDη hz (image_mono (Icc_subset_Icc_right hs) h)

/-- Points of the pocket (also in the lower half-plane) are alive before the landing. -/
theorem alive_pocket {z : ℂ} (hz : z ∈ D) {s : ℝ} (hs : s ∈ Ico 0 τ) : Alive U z s := by
  rcases le_total 0 z.im with h | h
  · exact S.alive_lt hs h (S.notMem_img_of_mem hz hs.2.le)
  · have hz' := S.hDconj z hz
    obtain ⟨v, hv⟩ := S.alive_lt hs (by rw [conj_im]; linarith) (S.notMem_img_of_mem hz' hs.2.le)
    have := InteractingSLE.isForwardSol_conj hv
    rw [conj_conj] at this
    exact ⟨_, this⟩

/-- Real points of the pocket are swallowed exactly at the landing. -/
theorem swallow {x : ℝ} (hx : x ∈ Ioo 0 x₀) : RealSwallowAt U x τ := by
  have hxD := (S.hDreal x).2 hx
  refine ⟨S.hτ, fun s hs => S.alive_pocket hxD hs, fun ⟨v, hv⟩ => ?_⟩
  refine InteractingSLE.ZhanGT4.A2TipSep.not_mem_closure_fwdHull_of_isForwardSol S.hU S.hτ.le hv ?_
  rw [_root_.mem_closure_iff]
  intro O hO hxO
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (hO.inter S.hDo) _ ⟨hxO, hxD⟩
  have hmem : (x : ℂ) + ((r / 2 : ℝ) : ℂ) * I ∈ ball (x : ℂ) r := by
    rw [mem_ball, dist_eq, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  refine ⟨_, (hsub hmem).1, ?_⟩
  rw [S.hull_end]
  refine Or.inr ⟨(hsub hmem).2, ?_⟩
  show 0 < ((x : ℂ) + ((r / 2 : ℝ) : ℂ) * I).im
  simp; linarith

/-! ### The chart at a time before the landing -/

theorem cont_shift (s : ℝ) : Continuous (shiftDrive U s) := by
  have := S.hU
  unfold QuantumZipper.RS.shiftDrive
  fun_prop

theorem hull_shift {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hsr : s + r < τ) {w : ℂ}
    (hw : w ∈ fwdHull (shiftDrive U s) r) : ∃ t ∈ Ioc s (s + r), w = fwdMap U s (η t) := by
  have hcb := InteractingSLE.isConformalBijection_fwdMapInv S.hU S.hU0 hs
  have hwH : w ∈ H := hw.1
  set z := fwdMapInv U s w with hz
  have hzm : z ∈ H \ fwdHull U s := hcb.2.mapsTo hwH
  have hzw : fwdMap U s z = w := QuantumZipper.RS.fwdMap_fwdMapInv S.hU S.hU0 hs hwH
  have h1 : z ∈ fwdHull U (s + r) \ fwdHull U s := by
    rw [QuantumZipper.fwdHull_add_diff S.hU hs hr]
    exact ⟨hzm, by rw [hzw]; exact hw⟩
  rw [S.hull _ ⟨by linarith, hsr⟩, S.hull s ⟨hs, by linarith⟩] at h1
  obtain ⟨⟨t, ht, hte⟩, h2⟩ := h1
  refine ⟨t, ⟨not_le.1 fun hts => h2 ⟨t, ⟨ht.1, hts⟩, hte⟩, ht.2⟩, by rw [hte, hzw]⟩

/-- The value at time `s` of a point of the curve after `s`. -/
theorem map_mem_H {s t : ℝ} (hs : 0 ≤ s) (ht : t ∈ Ioo s τ) : fwdMap U s (η t) ∈ H := by
  refine QuantumZipper.FwdHolo.mapsTo_fwdMap S.hU hs ⟨S.mem ⟨by linarith [ht.1], ht.2⟩, fun h => ?_⟩
  rw [S.hull s ⟨hs, ht.1.trans ht.2⟩] at h
  obtain ⟨u, hu, hue⟩ := h
  have := S.inj ⟨hu.1.le, by linarith [hu.2, ht.1, ht.2]⟩ ⟨by linarith [ht.1], ht.2.le⟩ hue
  linarith [hu.2, ht.1]

/-- **In the chart at a time before the landing, negative points are alive up to the landing.** -/
theorem neg_alive {s x : ℝ} (hs : s ∈ Ico 0 τ) (hx : x < 0) : Alive (shiftDrive U s) x (τ - s) := by
  have hVc := S.cont_shift s
  have hV0 : shiftDrive U s 0 = 0 := by simp [QuantumZipper.RS.shiftDrive]
  have hτs : 0 < τ - s := sub_pos.2 hs.2
  by_contra hdead
  have hNc : Continuous fun t => -shiftDrive U s t := hVc.neg
  have hN0 : (fun t => -shiftDrive U s t) 0 = 0 := by simp [hV0]
  have hx' : 0 < -x := neg_pos.2 hx
  obtain ⟨σ, hσ, hsw⟩ := InteractingSLE.exists_realSwallowAt hNc hN0 hx' hτs.le
    fun h => hdead (InteractingSLE.exists_isForwardSol_neg_iff.1 h)
  have hsw' := InteractingSLE.realSwallowAt_neg_iff.1 hsw
  rcases hσ.2.lt_or_eq with hlt | heq
  · -- swallowed before the landing: impossible for a simple curve
    have hcl : (x : ℂ) ∈ closure (fwdHull (shiftDrive U s) σ) := by
      by_contra hc
      exact hsw'.2.2 (Alive.of_real hVc (by rw [hV0]; exact hx.ne) hσ.1.le hc)
    have hhalf : (x : ℂ) ∉ closure (fwdHull (shiftDrive U s) (σ / 2)) := by
      obtain ⟨v, hv⟩ := hsw'.2.1 (σ / 2) ⟨by linarith [hσ.1], by linarith [hσ.1]⟩
      exact InteractingSLE.ZhanGT4.A2TipSep.not_mem_closure_fwdHull_of_isForwardSol hVc
        (by linarith [hσ.1]) hv
    set K : Set ℂ := (fun t => fwdMap U s (η t)) '' Icc (s + σ / 2) (s + σ) with hK
    have hIcc : Icc (s + σ / 2) (s + σ) ⊆ Ioo s τ := fun t ht =>
      ⟨by linarith [ht.1, hσ.1], by linarith [ht.2]⟩
    have hKc : IsCompact K := by
      refine isCompact_Icc.image_of_continuousOn ?_
      refine (QuantumZipper.FwdHolo.differentiableOn_fwdMap S.hU hs.1).continuousOn.comp
        (S.cont.mono fun t ht => ⟨by linarith [(hIcc ht).1, hs.1], (hIcc ht).2.le⟩) fun t ht => ?_
      have ht' := hIcc ht
      refine ⟨S.mem ⟨by linarith [ht'.1, hs.1], ht'.2⟩, fun h => ?_⟩
      rw [S.hull s hs] at h
      obtain ⟨u, hu, hue⟩ := h
      have := S.inj ⟨hu.1.le, by linarith [hu.2, hs.2]⟩ ⟨by linarith [ht'.1, hs.1], ht'.2.le⟩ hue
      linarith [hu.2, ht'.1]
    have hsub : fwdHull (shiftDrive U s) σ ⊆ fwdHull (shiftDrive U s) (σ / 2) ∪ K := by
      intro w hw
      obtain ⟨t, ht, rfl⟩ := S.hull_shift hs.1 hσ.1.le (by linarith) hw
      rcases le_total (s + σ / 2) t with h | h
      · exact Or.inr ⟨t, ⟨h, ht.2⟩, rfl⟩
      · left
        have hmem : η t ∈ fwdHull U (s + σ / 2) \ fwdHull U s := by
          rw [S.hull _ ⟨by linarith [hs.1, hσ.1], by linarith [hσ.1]⟩, S.hull s hs]
          refine ⟨⟨t, ⟨by linarith [ht.1, hs.1], h⟩, rfl⟩, ?_⟩
          rintro ⟨u, hu, hue⟩
          have := S.inj ⟨hu.1.le, by linarith [hu.2, hs.2]⟩
            ⟨by linarith [ht.1, hs.1], by linarith [ht.2]⟩ hue
          linarith [hu.2, ht.1]
        rw [QuantumZipper.fwdHull_add_diff S.hU hs.1 (by linarith [hσ.1])] at hmem
        exact hmem.2
    have h1 := closure_mono hsub hcl
    rw [closure_union, hKc.isClosed.closure_eq] at h1
    rcases h1 with h1 | ⟨t, ht, hte⟩
    · exact hhalf h1
    · have h2 : 0 < (fwdMap U s (η t)).im := S.map_mem_H hs.1 (hIcc ht)
      simp only at hte
      rw [hte] at h2
      simp at h2
  · -- swallowed at the landing: impossible together with a positive point
    have hy : x₀ / 2 ∈ Ioo 0 x₀ := ⟨by linarith [S.hx₀], by linarith [S.hx₀]⟩
    have hSy := S.swallow hy
    obtain ⟨v, hv⟩ := hSy.2.1 s hs
    have hssI : s ∈ Icc 0 s := ⟨hs.1, le_rfl⟩
    have hvs := InteractingSLE.fwdMap_eq_of_isForwardSol S.hU hv hssI
    have hreal := InteractingSLE.fwdMap_eq_ofReal_re S.hU hv hssI
    set y := (fwdMap U s ((x₀ / 2 : ℝ) : ℂ)).re with hydef
    have hy0 : 0 < y := InteractingSLE.re_fwdMap_pos S.hU S.hU0 hy.1 hv hssI
    have hySw : RealSwallowAt (shiftDrive U s) y (τ - s) := by
      refine ⟨hτs, fun r hr => ?_, fun ⟨w, hw⟩ => ?_⟩
      · obtain ⟨w, hw⟩ := hSy.2.1 (s + r) ⟨by linarith [hs.1, hr.1], by linarith [hr.2]⟩
        have hsI : s ∈ Icc 0 (s + r) := ⟨hs.1, by linarith [hr.1]⟩
        have e := InteractingSLE.fwdMap_eq_of_isForwardSol S.hU hw hsI
        have := QuantumZipper.isForwardSol_shift hw hs.1 hr.1
        rw [← e, hreal] at this
        exact ⟨_, this⟩
      · refine hSy.2.2 ⟨fun r => if r ≤ s then v r else w (r - s), ?_⟩
        rw [show τ = s + (τ - s) by ring]
        refine QuantumZipper.isForwardSol_glue hs.1 hτs.le hv ?_
        rw [← hvs, hreal]
        exact hw
    rw [heq] at hsw
    have l1 := InteractingSLE.tendsto_fwdMap_of_realSwallowAt hVc hV0 hy0 hySw
    have l2 := InteractingSLE.tendsto_fwdMap_of_realSwallowAt hNc hN0 hx' hsw
    have l3 : Tendsto (fun r => (fwdMap (shiftDrive U s) r y).re +
        (fwdMap (fun t => -shiftDrive U s t) r ((-x : ℝ) : ℂ)).re) (𝓝[<] (τ - s)) (𝓝 0) := by
      have := ((continuous_re.tendsto _).comp l1).add ((continuous_re.tendsto _).comp l2)
      simpa using this
    have hge : ∀ᶠ r in 𝓝[<] (τ - s), y - x ≤ (fwdMap (shiftDrive U s) r y).re +
        (fwdMap (fun t => -shiftDrive U s t) r ((-x : ℝ) : ℂ)).re := by
      filter_upwards [Ioo_mem_nhdsLT hτs] with r hr
      obtain ⟨v₁, hv₁⟩ := hySw.2.1 r ⟨hr.1.le, hr.2⟩
      obtain ⟨v₂, hv₂⟩ := hsw.2.1 r ⟨hr.1.le, hr.2⟩
      have hrI : r ∈ Icc 0 r := ⟨hr.1.le, le_rfl⟩
      have h0I : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr.1.le⟩
      have m1 := InteractingSLE.re_add_monotoneOn hVc hV0 hy0 hr.1.le hv₁ h0I hrI hr.1.le
      have m2 := InteractingSLE.re_add_monotoneOn hNc hN0 hx' hr.1.le hv₂ h0I hrI hr.1.le
      have e1 : v₁ 0 = y := by have := (hv₁.2 0 h0I).2; simpa [hV0] using this
      have e2 : v₂ 0 = ((-x : ℝ) : ℂ) := by have := (hv₂.2 0 h0I).2; simpa [hV0] using this
      rw [InteractingSLE.fwdMap_eq_of_isForwardSol hVc hv₁ hrI,
        InteractingSLE.fwdMap_eq_of_isForwardSol hNc hv₂ hrI]
      simp only [e1, e2, ofReal_re, hV0] at m1 m2
      linarith
    have := ge_of_tendsto l3 hge
    linarith

end Slit

end IGBlueprint.Lib.N5_4Fin
