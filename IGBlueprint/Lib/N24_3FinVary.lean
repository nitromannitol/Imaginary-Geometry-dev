import IGBlueprint.Lib.N24_3FinOld

/-! # Node 24.3: the image ray depends continuously on the ray

If rays converge locally uniformly, their traces converge in the Hausdorff sense (`hconv_rays`), the
image clocks and their inverses converge (`clk_vary`, `back_vary`), and so do the coordinates of the
image rays (`img_vary`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)

/-- Locally uniform convergence of rays to a continuous ray. -/
structure RConv (e : ℕ → PlaneRay) (e₀ : PlaneRay) : Prop where
  U : TendstoLocallyUniformly (fun n => (e n).U) e₀.U atTop
  X : TendstoLocallyUniformly (fun n => (e n).X) e₀.X atTop
  η : TendstoLocallyUniformly (fun n => (e n).η) e₀.η atTop
  cU : Continuous e₀.U
  cX : Continuous e₀.X
  cη : Continuous e₀.η

/-- The trace in the capacity clock grows at most exponentially. -/
theorem eta_le {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) {s : ℝ} (hs : s ≤ T) : ‖e.η s‖ ≤ 6*Real.exp s := by
  have h1 := F_driver hg hs
  have h2 : ‖cis (-e.U s)‖ = 1 := norm_cis' _
  have h3 := (hull_trace hg hs).F_est h2.le (by rintro h; rw [h,norm_zero] at h2; exact zero_ne_one h2)
  rw [h1,capOf_trace hg hs] at h3
  have h4 : ‖(Real.exp s : ℂ)/cis (-e.U s)‖ = Real.exp s := by
    rw [norm_div,h2,div_one,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  calc ‖e.η s‖ = ‖(e.η s - (Real.exp s : ℂ)/cis (-e.U s)) + (Real.exp s : ℂ)/cis (-e.U s)‖ := by rw [sub_add_cancel]
    _ ≤ 5*Real.exp s + Real.exp s := (norm_add_le _ _).trans (by rw [h4]; linarith)
    _ = _ := by ring

variable {e : ℕ → PlaneRay} {e₀ : PlaneRay} {T : ℕ → ℝ} {T₀ : ℝ}

theorem hconv_rays (hc : RConv e e₀) (hg : ∀ n, (e n).geometricTo (T n)) (hg₀ : e₀.geometricTo T₀) {s : ℕ → ℝ} {s₀ : ℝ}
    (hs : ∀ n, s n ≤ T n) (hs₀ : s₀ ≤ T₀) (h : Tendsto s atTop (𝓝 s₀)) : HConv (fun n => (e n).trace (s n)) (e₀.trace s₀) := by
  intro ε hε
  -- a time before which everything is small
  obtain ⟨R,hR,hRs⟩ : ∃ R : ℝ, (∀ r ≤ R, 6*Real.exp r < ε) ∧ R ≤ s₀-2 := by
    have h1 : Tendsto (fun r => 6*Real.exp r) atBot (𝓝 (6*0)) := Real.tendsto_exp_atBot.const_mul 6
    rw [mul_zero] at h1
    obtain ⟨R,hR⟩ := eventually_atBot.1 (h1.eventually (Iio_mem_nhds hε))
    exact ⟨min R (s₀-2),fun r hr => hR r (hr.trans (min_le_left _ _)),min_le_right _ _⟩
  have hu := (tendstoLocallyUniformly_iff_forall_isCompact.1 hc.η) (Icc R (s₀+1)) isCompact_Icc
  obtain ⟨δ,hδ,hcs⟩ := Metric.continuousAt_iff.1 (hc.cη.continuousAt (x := s₀)) (ε/4) (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu (ε/4) (by positivity),Metric.tendsto_nhds.1 h δ hδ,
    Metric.tendsto_nhds.1 h 1 one_pos] with n h1 h2 h3
  rw [Real.dist_eq,abs_lt] at h2 h3
  constructor
  · rintro z (rfl | ⟨r,hr,rfl⟩)
    · exact ⟨0,mem_insert _ _,by simpa using hε⟩
    · have hr' : r ≤ s n := hr
      rcases le_or_gt r R with h4 | h4
      · refine ⟨0,mem_insert _ _,?_⟩
        rw [dist_zero_right]
        exact (eta_le (hg n) (hr'.trans (hs n))).trans_lt (hR r h4)
      · have h5 := h1 r ⟨h4.le,by linarith⟩
        rw [dist_comm] at h5
        rcases le_or_gt r s₀ with h6 | h6
        · exact ⟨_,mem_insert_of_mem _ ⟨r,h6,rfl⟩,h5.trans (by linarith)⟩
        · refine ⟨_,mem_insert_of_mem _ ⟨s₀,self_mem_Iic,rfl⟩,?_⟩
          have h7 : dist (e₀.η r) (e₀.η s₀) < ε/4 := hcs (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
          have := dist_triangle ((e n).η r) (e₀.η r) (e₀.η s₀)
          linarith
  · rintro y (rfl | ⟨r,hr,rfl⟩)
    · exact ⟨0,mem_insert _ _,by simpa using hε⟩
    · have hr' : r ≤ s₀ := hr
      rcases le_or_gt r R with h4 | h4
      · refine ⟨0,mem_insert _ _,?_⟩
        rw [dist_zero_left]
        exact (eta_le hg₀ (hr'.trans hs₀)).trans_lt (hR r h4)
      · rcases le_or_gt r (s n) with h6 | h6
        · refine ⟨_,mem_insert_of_mem _ ⟨r,h6,rfl⟩,?_⟩
          have h5 := h1 r ⟨h4.le,by linarith⟩
          rw [dist_comm] at h5
          linarith
        · refine ⟨_,mem_insert_of_mem _ ⟨s n,self_mem_Iic,rfl⟩,?_⟩
          have h5 := h1 (s n) ⟨by linarith,by linarith⟩
          rw [dist_comm] at h5
          have h8 : dist (e₀.η (s n)) (e₀.η s₀) < ε/4 := hcs (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
          have h9 : dist (e₀.η r) (e₀.η s₀) < ε/4 := hcs (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
          have := dist_triangle ((e n).η (s n)) (e₀.η (s n)) (e₀.η r)
          have := dist_triangle_right (e₀.η (s n)) (e₀.η r) (e₀.η s₀)
          linarith

variable {U V : Set ℂ} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ}
  (S : Setup U V f g a C O h C' O' h') (hc : RConv e e₀) (m : ∀ n, Emb f C C' (e n) (T n)) (m₀ : Emb f C C' e₀ T₀)
include S hc m m₀

theorem clk_vary {s : ℕ → ℝ} {s₀ : ℝ} (hs : ∀ n, s n ≤ T n) (hs₀ : s₀ ≤ T₀) (h : Tendsto s atTop (𝓝 s₀)) :
    Tendsto (fun n => clk f (e n) (s n)) atTop (𝓝 (clk f e₀ s₀)) :=
  cap_image_tendsto S.c S.cl (fun n => (m n).hull (hs n)) (fun n => (m n).sC (hs n)) (m₀.hull hs₀) (m₀.sC hs₀)
    (hconv_rays hc (fun n => (m n).geo) m₀.geo hs hs₀ h)

variable (hT : Tendsto T atTop (𝓝 T₀))
include hT

theorem back_vary {u : ℕ → ℝ} {u₀ : ℝ} (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun n => back f (e n) (T n) (u n)) atTop (𝓝 (back f e₀ T₀ u₀)) := by
  set β := back f e₀ T₀ u₀ with hβ
  have hβT : β ≤ T₀ := back_le S m₀ u₀
  have hcβ : clk f e₀ β = min u₀ (clk f e₀ T₀) := clk_back S m₀ u₀
  have hlim : Tendsto (fun n => clk f (e n) (back f (e n) (T n) (u n))) atTop (𝓝 (clk f e₀ β)) := by
    simp only [fun n => clk_back S (m n) (u n)]
    rw [hcβ]
    exact hu.min (clk_vary S hc m m₀ (fun n => le_rfl) le_rfl hT)
  -- comparison at one time
  have hcmp : ∀ {r : ℝ}, r < T₀ → Tendsto (fun n => clk f (e n) (min r (T n))) atTop (𝓝 (clk f e₀ r)) ∧ ∀ᶠ n in atTop, r < T n := fun {r} hr => by
    refine ⟨clk_vary S hc m m₀ (fun n => min_le_right _ _) hr.le ?_,hT.eventually (Ioi_mem_nhds hr)⟩
    have := (tendsto_const_nhds (x := r)).min hT
    rwa [min_eq_left hr.le] at this
  rw [Metric.tendsto_atTop']
  intro δ hδ
  have h1 : ∀ᶠ n in atTop, β - δ < back f (e n) (T n) (u n) := by
    obtain ⟨k1,k2⟩ := hcmp (r := β-δ) (by linarith)
    have h2 : clk f e₀ (β-δ) < clk f e₀ β := clk_strict S m₀ (show β-δ ≤ T₀ by linarith) hβT (by linarith)
    filter_upwards [k1.eventually_lt hlim h2,k2] with n h3 h4
    rw [min_eq_left h4.le] at h3
    by_contra! h5
    exact absurd ((clk_strict S (m n)).monotoneOn (back_le S (m n) _) h4.le h5) (not_le.2 h3)
  have h2 : ∀ᶠ n in atTop, back f (e n) (T n) (u n) < β + δ := by
    rcases lt_or_ge (β+δ/2) T₀ with h3 | h3
    · obtain ⟨k1,k2⟩ := hcmp h3
      have h4 : clk f e₀ β < clk f e₀ (β+δ/2) := clk_strict S m₀ hβT h3.le (by linarith)
      filter_upwards [hlim.eventually_lt k1 h4,k2] with n h5 h6
      rw [min_eq_left h6.le] at h5
      by_contra! h7
      exact absurd ((clk_strict S (m n)).monotoneOn h6.le (back_le S (m n) _) (by linarith)) (not_le.2 h5)
    · filter_upwards [hT.eventually (Iio_mem_nhds (show T₀ < β+δ by linarith))] with n h5
      exact (back_le S (m n) _).trans_lt h5
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h1.and h2)
  exact ⟨N,fun n hn => by
    have := hN n (le_of_lt hn)
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith [this.1,this.2]⟩

/-- **The coordinates of the image ray converge.** -/
theorem img_vary {u : ℕ → ℝ} {u₀ : ℝ} (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun n => (imgRay f a h (e n) (T n)).U (u n)) atTop (𝓝 ((imgRay f a h e₀ T₀).U u₀)) ∧
    Tendsto (fun n => (imgRay f a h (e n) (T n)).X (u n)) atTop (𝓝 ((imgRay f a h e₀ T₀).X u₀)) ∧
    Tendsto (fun n => (imgRay f a h (e n) (T n)).η (u n)) atTop (𝓝 ((imgRay f a h e₀ T₀).η u₀)) := by
  have hb := back_vary S hc m m₀ hT hu
  have hl := fun n => back_le S (m n) (u n)
  have hl₀ := back_le S m₀ u₀
  have hK := hconv_rays hc (fun n => (m n).geo) m₀.geo hl hl₀ hb
  have hUU := hc.U.tendsto_comp hc.cU.continuousAt hb
  have hXX := hc.X.tendsto_comp hc.cX.continuousAt hb
  have hηη := hc.η.tendsto_comp hc.cη.continuousAt hb
  have key : ∀ {x : ℕ → ℝ} {x₀ : ℝ}, Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun n => ell f a h ((e n).trace (back f (e n) (T n) (u n))) (x n)) atTop (𝓝 (ell f a h (e₀.trace (back f e₀ T₀ u₀)) x₀)) := fun {x x₀} hx => by
    have h2 := Lam_tendsto S.c S.cl (fun n => (m n).hull (hl n)) (fun n => (m n).sC (hl n)) (m₀.hull hl₀) (m₀.sC hl₀)
      hK (a := a) (ζ := (x₀ : ℂ)) (by simp) (by simpa using half_pos S.cl.pos) ((Complex.continuous_ofReal.tendsto _).comp hx)
    exact (Complex.continuous_re.tendsto _).comp h2
  have hV := hUU.add hXX
  refine ⟨(key hUU.neg).neg,(key hUU.neg).sub (key hV.neg),?_⟩
  have hin : e₀.η (back f e₀ T₀ u₀) ∈ U := S.cl.KU (m₀.sC hl₀) (mem_insert_of_mem _ ⟨_,self_mem_Iic,rfl⟩)
  exact (S.c.fd.continuousOn.continuousAt (S.c.oU.mem_nhds hin)).tendsto.comp hηη

end IGBlueprint.Lib.N24_3Fin
