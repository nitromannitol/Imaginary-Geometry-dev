import IGBlueprint.Lib.N27_4HeldCut

/-!
# Boundary values of a cap at the landing of the incoming curve (node 27.4)

`F` is a cap chart with values in a compact set `K' ⊆ K`, and `G` is its reading in the landing chart
of the stage after the cut, extended across the real segment. The receiver is read near `0`
(`tip`). Then `extH F` is continuous and injective up to the real segment, sends `0` to the landing
point, the `σ`-ray into the receiver after the matching time, and the other ray into the incoming
curve between the cut and the landing.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric InteractingSLE
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)
open scoped NNReal ENNReal

namespace IGBlueprint.N27_4HeldCut

open IGBlueprint.Lib

open N27_4LandingBank N27_4CapBoundary

local notation "HH" => QuantumZipper.H

variable {σ : ℝ} {Q : Stage} {P f : ℂ → ℂ} {K S : Set ℂ} {a b : ℝ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0}
  {s₀ t₀ t₁ : ℝ} {h : HeldCut σ Q P f K S a b X φ s₀ t₀ t₁} {K' : Set ℂ} {F G : ℂ → ℂ}

/-- A cap chart `F` and its reading `G` in the landing chart. -/
structure CapRead (h : HeldCut σ Q P f K S a b X φ s₀ t₀ t₁) (K' : Set ℂ) (F G : ℂ → ℂ) : Prop where
  cpt : IsCompact K'
  sub : K' ⊆ K
  maps : MapsTo F (halfDisk 4) K'
  G_diff : DifferentiableOn ℂ G (ball 0 4)
  G_H : MapsTo G (halfDisk 4) HH
  G_real : ∀ x ∈ Ioo (-4 : ℝ) 4, (G x).im = 0
  G_mono : StrictMonoOn (fun x : ℝ => (G x).re) (Ioo (-4) 4)
  G_inj : InjOn G (halfDisk 4 ∪ Complex.ofReal '' Ioo (-4) 4)
  eq : ∀ z ∈ halfDisk 4, f (F z) = h.shore (G z)

namespace CapRead

section

variable (c : CapRead h K' F G)
include c

theorem G_cont : ContinuousOn G (ball 0 4) := c.G_diff.continuousOn

theorem shore_mem {z : ℂ} (hz : z ∈ shoreDisk 4) : z ∈ halfDisk 4 ∪ Complex.ofReal '' Ioo (-4) 4 := by
  by_cases hH : 0 < z.im
  · exact Or.inl ⟨hH, mem_ball_zero_iff.2 hz.2⟩
  · have him : z.im = 0 := le_antisymm (not_lt.1 hH) hz.1
    have hre : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using him)
    have hn := hz.2
    rw [hre, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hn
    exact Or.inr ⟨z.re, hn, hre.symm⟩

theorem real_mem {x : ℝ} (hx : x ∈ Ioo (-4 : ℝ) 4) : (x : ℂ) ∈ shoreDisk 4 :=
  ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx⟩

theorem G_eq {x : ℝ} (hx : x ∈ Ioo (-4 : ℝ) 4) : G x = (((G x).re : ℝ) : ℂ) :=
  Complex.ext (by simp) (by simpa using c.G_real x hx)

theorem G_Hbar {z : ℂ} (hz : z ∈ shoreDisk 4) : G z ∈ Hbar := by
  rcases c.shore_mem hz with hH | ⟨x, hx, rfl⟩
  · exact QuantumZipper.H_subset_Hbar (c.G_H hH)
  · exact (c.G_real x hx).ge

theorem shore_cont : ContinuousOn (fun z => h.shore (G z)) (shoreDisk 4) :=
  h.shore_cont.comp (c.G_cont.mono fun _ hz => mem_ball_zero_iff.2 hz.2) fun _ hz => c.G_Hbar hz

theorem f_cont : ContinuousOn f K' := h.f_cont_K.mono c.sub

theorem f_inj : InjOn f K' := h.f_inj_K.mono c.sub

theorem spec {z : ℂ} (hz : z ∈ shoreDisk 4) :
    extH F z ∈ K' ∧ f (extH F z) = h.shore (G z) ∧ Tendsto F (𝓝[H] z) (𝓝 (extH F z)) :=
  extH_spec c.cpt c.f_cont c.f_inj c.maps c.shore_cont c.eq hz

theorem ext_cont : ContinuousOn (extH F) (shoreDisk 4) :=
  continuousOn_extH c.cpt c.f_cont c.f_inj c.maps c.shore_cont c.eq

theorem ext_H {z : ℂ} (hz : z ∈ shoreDisk 4) : extH F z ∈ HH := h.K_sub (c.sub (c.spec hz).1)

theorem shore_mem_K {z : ℂ} (hz : z ∈ shoreDisk 4) : h.shore (G z) ∈ f '' K :=
  ⟨extH F z, c.sub (c.spec hz).1, (c.spec hz).2.1⟩

theorem ext_inj : InjOn (extH F) (shoreDisk 4) := by
  refine injOn_extH c.cpt c.f_cont c.f_inj c.maps c.shore_cont c.eq Subset.rfl ?_
  intro z hz w hw he
  exact c.G_inj (c.shore_mem hz) (c.shore_mem hw)
    (h.shore_inj ⟨c.G_Hbar hz, c.shore_mem_K hz⟩ ⟨c.G_Hbar hw, c.shore_mem_K hw⟩ he)

theorem zero_mem : (0 : ℂ) ∈ shoreDisk 4 := ⟨by simp, by simp⟩

end

end CapRead

/-- A cap chart whose value at `0` is the landing point. -/
structure CapChart (h : HeldCut σ Q P f K S a b X φ s₀ t₀ t₁) (K' : Set ℂ) (F G : ℂ → ℂ) : Prop
    extends CapRead h K' F G where
  tip : ∃ y : ℕ → ℂ, (∀ n, y n ∈ halfDisk 4) ∧ Tendsto y atTop (𝓝 0) ∧
    Tendsto (fun n => F (y n)) atTop (𝓝 (a s₀))

namespace CapChart

section

variable (c : CapChart h K' F G)
include c

theorem G_zero : G 0 = 0 := by
  obtain ⟨y, hy, hyl, hyF⟩ := c.tip
  have h1 : Tendsto (fun n => h.shore (G (y n))) atTop (𝓝 (h.shore (G 0))) :=
    (c.shore_cont 0 c.zero_mem).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hyl, Eventually.of_forall fun n => ⟨le_of_lt (hy n).1, mem_ball_zero_iff.1 (hy n).2⟩⟩)
  have h2 : Tendsto (fun n => f (F (y n))) atTop (𝓝 (f (a s₀))) :=
    (h.f_cont.continuousAt (N1_1.isOpen_H.mem_nhds (h.a_H s₀ h.s_mem))).tendsto.comp hyF
  have h3 : h.shore (G 0) = h.shore 0 := by
    rw [h.shore_zero, ← h.land]
    exact tendsto_nhds_unique h1 (h2.congr fun n => c.eq _ (hy n))
  refine h.shore_inj ⟨c.G_Hbar c.zero_mem, c.shore_mem_K c.zero_mem⟩ ⟨zero_mem_Hbar, ?_⟩ h3
  rw [h.shore_zero]
  exact mem_image_of_mem f h.land_mem

theorem ext_zero : extH F 0 = b t₁ := by
  have h0 := (c.spec c.zero_mem).2.1
  rw [c.G_zero, h.shore_zero] at h0
  exact h.f_inj (c.ext_H c.zero_mem) (h.K_sub h.land_mem) h0

theorem G_sign {x : ℝ} (hx : x ∈ Ioo (-4 : ℝ) 4) :
    (0 < σ * x → 0 < σ * (G x).re) ∧ (σ * x < 0 → σ * (G x).re < 0) := by
  have h0 : (0 : ℝ) ∈ Ioo (-4 : ℝ) 4 := by constructor <;> norm_num
  have e0 : (G ((0 : ℝ) : ℂ)).re = 0 := by rw [Complex.ofReal_zero, c.G_zero, Complex.zero_re]
  have hp : 0 < x → 0 < (G x).re := fun hh => by
    have := c.G_mono h0 hx hh
    simpa only [e0] using this
  have hn : x < 0 → (G x).re < 0 := fun hh => by
    have := c.G_mono hx h0 hh
    simpa only [e0] using this
  rcases h.sign with rfl | rfl
  · simpa using And.intro hp hn
  · constructor
    · intro hh
      linarith [hn (by linarith)]
    · intro hh
      linarith [hp (by linarith)]

/-- The boundary map of the stage read in the cap. -/
def bank (_ : CapChart h K' F G) (x : ℝ) : ℝ :=
  (extendFrom HH (fwdMapInv Q.toDrive.realDriver (φ t₁)) (G x)).re

theorem bank_cont : ContinuousOn c.bank (Ioo (-4) 4) := by
  refine Complex.continuous_re.comp_continuousOn (h.bdry_cont.comp ?_ fun x hx =>
    c.G_Hbar (c.real_mem hx))
  exact c.G_cont.comp Complex.continuous_ofReal.continuousOn fun x hx =>
    mem_ball_zero_iff.2 (c.real_mem hx).2

theorem bank_zero : c.bank 0 = (Q.η (φ t₁)).re := by
  have := h.banks.tip
  rw [Real.toNNReal_coe] at this
  rw [bank, Complex.ofReal_zero, c.G_zero, this]

/-- On the closed `σ`-ray the boundary map is real. -/
theorem bank_eq {x : ℝ} (hx : x ∈ Ioo (-4 : ℝ) 4) (hs : 0 ≤ σ * x) :
    extendFrom HH (fwdMapInv Q.toDrive.realDriver (φ t₁)) (G x) = (c.bank x : ℂ) ∧
      (0 < σ * x → σ * (Q.η (φ t₁)).re < σ * c.bank x) := by
  have hσ : σ ≠ 0 := by rcases h.sign with rfl | rfl <;> norm_num
  rcases hs.eq_or_lt with h0 | h0
  · have hx0 : x = 0 := (mul_eq_zero.1 h0.symm).resolve_left hσ
    refine ⟨?_, fun hp => absurd hp (by rw [← h0]; exact lt_irrefl 0)⟩
    subst hx0
    have := h.banks.tip
    rw [Real.toNNReal_coe] at this
    rw [c.bank_zero, Complex.ofReal_zero, c.G_zero, this]
    exact h.tip_eq
  · have hG := (c.G_sign hx).1 h0
    obtain ⟨x', hx', he⟩ := h.banks.front _ hG
    rw [← c.G_eq hx] at he
    have hb : c.bank x = x' := by rw [bank, he, Complex.ofReal_re]
    exact ⟨by rw [he, hb], fun _ => by rw [hb]; linarith⟩

/-- Equal bank coordinates mean equal physical points. -/
theorem ext_eq_a {x : ℝ} (hx : x ∈ Ioo (-4 : ℝ) 4) (hs : 0 ≤ σ * x) {u : ℝ} (hu : u ∈ Ico s₀ 1)
    (he : c.bank x = X u) : extH F x = a u := by
  refine h.f_inj (c.ext_H (c.real_mem hx)) (h.a_H u ⟨h.s_mem.1.trans_le hu.1, hu.2⟩) ?_
  rw [(c.spec (c.real_mem hx)).2.1, HeldCut.shore, (c.bank_eq hx hs).1, he, ← h.X_eq u hu]

theorem scale_mem {x : ℝ} (hx : x ∈ Ioo (-4 : ℝ) 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t * x ∈ Ioo (-4 : ℝ) 4 := by
  rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_nonneg ht.1]
  have := abs_lt.2 hx
  nlinarith [ht.2, abs_nonneg x]

/-- The `σ`-ray of the cap reads the receiver after the matching time and before any time where the
receiver is outside `K'`. -/
theorem front {x : ℝ} (hx : x ∈ Ioo (-4 : ℝ) 4) (hs : 0 < σ * x) {uE : ℝ} (hE : uE ∈ Ioo s₀ 1)
    (hEK : a uE ∉ K') : ∃ u ∈ Ioo s₀ uE, extH F x = a u := by
  have hσ : σ ≠ 0 := by rcases h.sign with rfl | rfl <;> norm_num
  have hg : ContinuousOn (fun t : ℝ => σ * c.bank (t * x)) (Icc 0 1) :=
    continuousOn_const.mul (c.bank_cont.comp (continuous_id.mul continuous_const).continuousOn
      fun t ht => c.scale_mem hx ht)
  have hsg : ∀ t : ℝ, 0 ≤ t → 0 ≤ σ * (t * x) := fun t ht => by
    rw [mul_left_comm]
    exact mul_nonneg ht hs.le
  have hlt : σ * c.bank x < σ * X uE := by
    by_contra hle
    have h0 : σ * c.bank (0 * x) ≤ σ * X uE := by
      rw [zero_mul, c.bank_zero]
      exact (h.X_gt hE).le
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hg
      (show σ * X uE ∈ Icc (σ * c.bank (0 * x)) (σ * c.bank (1 * x)) from
        ⟨h0, by rw [one_mul]; exact not_lt.1 hle⟩)
    have hm := c.scale_mem hx ht
    apply hEK
    rw [← c.ext_eq_a hm (hsg t ht.1) ⟨hE.1.le, hE.2⟩ (mul_left_cancel₀ hσ he)]
    exact (c.spec (c.real_mem hm)).1
  have hgt := (c.bank_eq hx hs.le).2 hs
  have hXc : ContinuousOn (fun u => σ * X u) (Icc s₀ uE) :=
    continuousOn_const.mul (h.X_cont.mono fun u hu => ⟨hu.1, hu.2.trans_lt hE.2⟩)
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc hE.1.le hXc
    (show σ * c.bank x ∈ Icc (σ * X s₀) (σ * X uE) from ⟨by rw [h.X_land]; exact hgt.le, hlt.le⟩)
  change σ * X u = σ * c.bank x at he
  refine ⟨u, ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩,
    c.ext_eq_a hx hs.le ⟨hu.1, hu.2.trans_lt hE.2⟩ (mul_left_cancel₀ hσ he.symm)⟩
  · rintro rfl
    rw [h.X_land] at he
    exact hgt.ne he
  · rintro rfl
    exact hlt.ne he.symm

/-- The other ray of the cap reads the incoming curve between the cut and the landing. -/
theorem back {x : ℝ} (hx : x ∈ Ioo (-4 : ℝ) 4) (hs : σ * x < 0) :
    ∃ v ∈ Ioo t₀ t₁, extH F x = b v := by
  have hK := c.shore_mem_K (c.real_mem hx)
  have hG := (c.G_sign hx).2 hs
  rw [c.G_eq hx] at hK
  rcases h.real_cases hK with ⟨h1, -⟩ | h1 | ⟨-, ρ, hρ0, hρ, he⟩
  · exact absurd h1 (not_lt.2 hG.le)
  · rw [h1, mul_zero] at hG
    exact absurd hG (lt_irrefl _)
  rw [← c.G_eq hx] at he
  obtain ⟨v, hv, hvρ⟩ := intermediate_value_Icc h.t_mem.2.1.le
    (h.φ_cont.mono fun v hv => ⟨hv.1, hv.2.trans_lt h.t_mem.2.2⟩)
    (show ρ ∈ Icc (φ t₀) (φ t₁) by rw [h.φ_zero]; exact ⟨hρ0.le, hρ.le⟩)
  have hv0 : t₀ < v := lt_of_le_of_ne hv.1 (by rintro rfl; rw [h.φ_zero] at hvρ; exact hρ0.ne hvρ)
  have hv1 : v < t₁ := lt_of_le_of_ne hv.2 (by rintro rfl; exact hρ.ne hvρ.symm)
  refine ⟨v, ⟨hv0, hv1⟩, h.f_inj (c.ext_H (c.real_mem hx))
    (h.b_H v ⟨h.t_mem.1.trans_lt hv0, hv1.trans h.t_mem.2.2⟩) ?_⟩
  rw [(c.spec (c.real_mem hx)).2.1, HeldCut.shore, he, h.φ_eq v ⟨hv0, hv1.trans h.t_mem.2.2⟩, hvρ]

/-! ### Parameters near the landing -/

theorem closedHalf_real {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : (x : ℂ) ∈ closedHalf 2 :=
  ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.2 hx).trans (by norm_num)⟩

/-- A family of real points of the cap whose images converge to the landing point tends to `0`. -/
theorem param_of_eventually {l : Filter ℝ} [l.NeBot] {R : ℝ → Prop} {γ : ℝ → ℂ}
    (hγ : Tendsto γ l (𝓝 (b t₁)))
    (hex : ∀ᶠ u in l, ∃ x ∈ Icc (-1 : ℝ) 1, R x ∧ extH F x = γ u) :
    ∃ x : ℝ → ℝ, Tendsto x l (𝓝 0) ∧ ∀ᶠ u in l, x u ∈ Icc (-1 : ℝ) 1 ∧ R (x u) ∧
      extH F (x u) = γ u := by
  classical
  let x : ℝ → ℝ := fun u => if hu : ∃ x ∈ Icc (-1 : ℝ) 1, R x ∧ extH F x = γ u then hu.choose else 0
  have hx : ∀ᶠ u in l, x u ∈ Icc (-1 : ℝ) 1 ∧ R (x u) ∧ extH F (x u) = γ u := by
    filter_upwards [hex] with u hu
    have : x u = hu.choose := dif_pos hu
    rw [this]
    exact hu.choose_spec
  refine ⟨x, ?_, hx⟩
  have h0 : Tendsto (fun u => ((x u : ℝ) : ℂ)) l (𝓝 0) := by
    refine tendsto_reading c.ext_cont c.ext_inj (show (2 : ℝ) < 4 by norm_num)
      (hx.mono fun u hu => c.closedHalf_real hu.1) ⟨by simp, by simp⟩ ?_
    rw [c.ext_zero]
    exact hγ.congr' (hx.mono fun u hu => hu.2.2.symm)
  have h1 := (Complex.continuous_re.tendsto 0).comp h0
  rw [Complex.zero_re] at h1
  exact h1.congr fun u => Complex.ofReal_re _

theorem front_param : ∃ x : ℝ → ℝ, Tendsto x (𝓝[>] s₀) (𝓝 0) ∧
    ∀ᶠ u in 𝓝[>] s₀, x u ∈ Icc (-1 : ℝ) 1 ∧ 0 < σ * x u ∧ extH F (x u) = a u := by
  have hσ : σ ≠ 0 := by rcases h.sign with rfl | rfl <;> norm_num
  have hσ1 : σ ∈ Icc (-1 : ℝ) 1 := by rcases h.sign with rfl | rfl <;> constructor <;> norm_num
  have hσ4 : σ ∈ Ioo (-4 : ℝ) 4 := ⟨by linarith [hσ1.1], by linarith [hσ1.2]⟩
  refine c.param_of_eventually (l := 𝓝[>] s₀) (R := fun x => 0 < σ * x) (γ := a) ?_ ?_
  · rw [← h.land]
    exact (h.a_cont.continuousAt (isOpen_Ioo.mem_nhds h.s_mem)).tendsto.mono_left nhdsWithin_le_nhds
  have hg : ContinuousOn (fun t : ℝ => σ * c.bank (t * σ)) (Icc 0 1) :=
    continuousOn_const.mul (c.bank_cont.comp (continuous_id.mul continuous_const).continuousOn
      fun t ht => c.scale_mem hσ4 ht)
  have hgt := (c.bank_eq hσ4 (by rw [h.sq_sign]; exact zero_le_one)).2
    (by rw [h.sq_sign]; exact zero_lt_one)
  have hX : ∀ᶠ u in 𝓝[>] s₀, σ * X u < σ * c.bank σ := by
    have hc : ContinuousWithinAt (fun u => σ * X u) (Ico s₀ 1) s₀ :=
      (continuousOn_const.mul h.X_cont) s₀ ⟨le_rfl, h.s_mem.2⟩
    have hle : 𝓝[>] s₀ ≤ 𝓝[Ico s₀ 1] s₀ := nhdsWithin_le_iff.2
      (mem_of_superset (Ioo_mem_nhdsGT h.s_mem.2) Ioo_subset_Ico_self)
    exact hle (hc.tendsto (Iio_mem_nhds (by rw [h.X_land]; exact hgt)))
  filter_upwards [hX, Ioo_mem_nhdsGT h.s_mem.2] with u hu hu1
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hg
    (show σ * X u ∈ Icc (σ * c.bank (0 * σ)) (σ * c.bank (1 * σ)) by
      rw [zero_mul, one_mul, c.bank_zero]
      exact ⟨(h.X_gt hu1).le, hu.le⟩)
  change σ * c.bank (t * σ) = σ * X u at he
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by
    rintro rfl
    rw [zero_mul, c.bank_zero] at he
    exact (h.X_gt hu1).ne he)
  have hs : σ * (t * σ) = t := by rw [mul_left_comm, h.sq_sign, mul_one]
  refine ⟨t * σ, ?_, by change 0 < σ * (t * σ); rw [hs]; exact ht0, c.ext_eq_a (c.scale_mem hσ4 ht) (by rw [hs]; exact ht.1)
    ⟨hu1.1.le, hu1.2⟩ (mul_left_cancel₀ hσ he)⟩
  rw [mem_Icc, ← abs_le, abs_mul, abs_of_nonneg ht.1]
  have := abs_le.2 hσ1
  nlinarith [ht.2, abs_nonneg σ]

theorem back_param : ∃ y : ℝ → ℝ, Tendsto y (𝓝[<] t₁) (𝓝 0) ∧
    ∀ᶠ v in 𝓝[<] t₁, y v ∈ Icc (-1 : ℝ) 1 ∧ σ * y v < 0 ∧ extH F (y v) = b v := by
  refine c.param_of_eventually (l := 𝓝[<] t₁) (R := fun y => σ * y < 0) (γ := b) ?_ ?_
  · exact (h.b_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨h.t₁_pos, h.t_mem.2.2⟩)).tendsto.mono_left
      nhdsWithin_le_nhds
  obtain ⟨y, hy, hev⟩ := h.banks.back_param
  have hG : ContinuousOn (fun x : ℝ => (G x).re) (Icc (-1) 1) :=
    Complex.continuous_re.comp_continuousOn (c.G_cont.comp Complex.continuous_ofReal.continuousOn
      fun x hx => mem_ball_zero_iff.2 (closedHalf_subset (show (2 : ℝ) < 4 by norm_num)
        (c.closedHalf_real hx)).2)
  have e0 : (G ((0 : ℝ) : ℂ)).re = 0 := by rw [Complex.ofReal_zero, c.G_zero, Complex.zero_re]
  have hlo : (G ((-1 : ℝ) : ℂ)).re < 0 := by
    have := c.G_mono (show (-1 : ℝ) ∈ Ioo (-4 : ℝ) 4 by constructor <;> norm_num)
      (show (0 : ℝ) ∈ Ioo (-4 : ℝ) 4 by constructor <;> norm_num) (by norm_num)
    simpa only [e0] using this
  have hhi : 0 < (G ((1 : ℝ) : ℂ)).re := by
    have := c.G_mono (show (0 : ℝ) ∈ Ioo (-4 : ℝ) 4 by constructor <;> norm_num)
      (show (1 : ℝ) ∈ Ioo (-4 : ℝ) 4 by constructor <;> norm_num) (by norm_num)
    simpa only [e0] using this
  -- the clock reaches the landing time from below
  have hclock : Tendsto (fun v => ((φ v : ℝ≥0) : ℝ)) (𝓝[<] t₁) (𝓝[<] ((φ t₁ : ℝ≥0) : ℝ)) := by
    have hle : 𝓝[<] t₁ ≤ 𝓝[Ico t₀ 1] t₁ := nhdsWithin_le_iff.2
      (mem_of_superset (Ioo_mem_nhdsLT h.t_mem.2.1) fun x hx => ⟨hx.1.le, hx.2.trans h.t_mem.2.2⟩)
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (NNReal.continuous_coe.tendsto _).comp ((h.φ_cont t₁ h.t₁_mem).tendsto.mono_left hle)
    · filter_upwards [Ioo_mem_nhdsLT h.t_mem.2.1] with v hv
      exact NNReal.coe_lt_coe.2 (h.φ_mono ⟨hv.1.le, hv.2.trans h.t_mem.2.2⟩ h.t₁_mem hv.2)
  filter_upwards [hclock.eventually hev, (hy.comp hclock).eventually (Ioo_mem_nhds hlo hhi),
    Ioo_mem_nhdsLT h.t_mem.2.1] with v ⟨hv1, hv2⟩ hv3 hv4
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hG ⟨hv3.1.le, hv3.2.le⟩
  change (G x).re = y (φ v) at he
  have hx4 : x ∈ Ioo (-4 : ℝ) 4 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hGx : G x = (y (φ v) : ℂ) := by rw [c.G_eq hx4, he]
  refine ⟨x, hx, ?_, ?_⟩
  · change σ * x < 0
    by_contra hle
    rcases (not_lt.1 hle).eq_or_lt with h0 | h0
    · have hx0 : x = 0 := (mul_eq_zero.1 h0.symm).resolve_left
        (by rcases h.sign with rfl | rfl <;> norm_num)
      rw [← he, hx0, e0, mul_zero] at hv1
      exact lt_irrefl _ hv1
    · have := (c.G_sign hx4).1 h0
      rw [he] at this
      linarith
  · refine h.f_inj (c.ext_H (c.real_mem hx4))
      (h.b_H v ⟨h.t_mem.1.trans_lt hv4.1, hv4.2.trans h.t_mem.2.2⟩) ?_
    rw [(c.spec (c.real_mem hx4)).2.1, HeldCut.shore, hGx, hv2,
      h.φ_eq v ⟨hv4.1, hv4.2.trans h.t_mem.2.2⟩]
    simp only [Real.toNNReal_coe]

end

end CapChart

end IGBlueprint.N27_4HeldCut
