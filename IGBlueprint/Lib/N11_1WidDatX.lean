import IGBlueprint.Lib.N11_1FinDat
import IGBlueprint.Lib.N11_1WidDat
import IGBlueprint.Lib.N11_1WidPair

/-! # Node 11.1 for wider gates: matching boundary data in two charts -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open Filter
open Topology
open Set
open Function
open Metric
open InnerProductSpace
open IGBlueprint.Lib.N11_1FinCov hiding ball_cell cell_log cpt cpt_mem exists_inner exists_local
  exists_log_bound exists_unif exists_uniform slope_int volume_box_ccells wt wt_int wt_le wt_meas
  wt_nonneg
open IGBlueprint.Lib.Wid.N11_1FinCov
open QuantumZipper (H)

namespace IGBlueprint.Lib.Wid.N11_1FinRail

open IGBlueprint.Lib.N11_1FinRail

variable [Tall]

variable {D D' : Set ℂ} {N N' F P P' : ℂ → ℂ}

variable {b b' : ℂ → ℝ} {B c : ℝ} {Bad Bad' : Finset ℝ} {h h' : ℝ → ℝ}

theorem be_harm (hP : Rail P) (hb : Dat b B Bad h) : HarmonicOnNhd (be c P b) H := fun ζ hζ => by
  have h1 : 0 < (ζ - P q).im := by
    rw [Pq_real hP, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact hζ
  have h2 : AnalyticAt ℂ (fun w : ℂ => Complex.log (w - P q)) ζ :=
    (analyticAt_id.sub analyticAt_const).clog (Complex.mem_slitPlane_iff.2 (Or.inr h1.ne'))
  have h3 := (hb.harm ζ hζ).sub (h2.harmonicAt_im.const_smul (c := 2 * c))
  have h4 : be c P b = b - (2 * c) • fun w => (Complex.log (w - P q)).im := by
    funext w
    simp [be, Complex.log_im]
  rw [h4]
  exact h3

theorem be_le (hP : Rail P) (hb : Dat b B Bad h) {ζ : ℂ} (hζ : ζ ∈ H) :
    |be c P b ζ| ≤ B + 2 * |c| * Real.pi := by
  have h1 := hb.le ζ hζ
  have h2 : |(ζ - P q).arg| ≤ Real.pi := Complex.abs_arg_le_pi _
  rw [be]
  refine (abs_sub _ _).trans (add_le_add h1 ?_)
  rw [abs_mul, abs_mul, abs_two]
  gcongr

/-- **The boundary values of the difference of the corrected functions.** -/
theorem v2_bd (hN : Gt D N F P) (hN' : Gt D' N' F P') (hb : Dat b B Bad h) (hb' : Dat b' B Bad' h')
    {O : Set ℂ} (hO : O ⊆ D ∩ D') {p : ℂ} (hp : p ∉ D) (hp' : p ∉ D')
    (hm : Match O N N' P P' c Bad Bad' h h' p) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[O] p, |be c P b (N z) - be c P' b' (N' z)| ≤
      ε * (bars (insert (P q).re Bad) (N z) + bars (insert (P' q).re Bad') (N' z)) + η := by
  by_contra hcon
  have h1 : ∃ᶠ z in 𝓝[O] p, ¬|be c P b (N z) - be c P' b' (N' z)| ≤
      ε * (bars (insert (P q).re Bad) (N z) + bars (insert (P' q).re Bad') (N' z)) + η :=
    not_eventually.1 hcon
  rw [frequently_iff_neBot] at h1
  set 𝒰 := Ultrafilter.of (𝓝[O] p ⊓ 𝓟 {z | ¬|be c P b (N z) - be c P' b' (N' z)| ≤
      ε * (bars (insert (P q).re Bad) (N z) + bars (insert (P' q).re Bad') (N' z)) + η}) with h𝒰
  have hle : (𝒰 : Filter ℂ) ≤ 𝓝[O] p := (Ultrafilter.of_le _).trans inf_le_left
  have hbad : ∀ᶠ z in (𝒰 : Filter ℂ), ¬|be c P b (N z) - be c P' b' (N' z)| ≤
      ε * (bars (insert (P q).re Bad) (N z) + bars (insert (P' q).re Bad') (N' z)) + η :=
    ((Ultrafilter.of_le _).trans inf_le_right) (mem_principal_self _)
  have hOe : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ O := hle self_mem_nhdsWithin
  have hu : ∀ᶠ z in (𝒰 : Filter ℂ), 0 < (N z).im := hOe.mono fun z hz => hN.ch.up z (hO hz).1
  have hu' : ∀ᶠ z in (𝒰 : Filter ℂ), 0 < (N' z).im := hOe.mono fun z hz => hN'.ch.up z (hO hz).2
  set C := (B + 2 * |c| * Real.pi) + (B + 2 * |c| * Real.pi) with hC
  have hbound : ∀ᶠ z in (𝒰 : Filter ℂ), |be c P b (N z) - be c P' b' (N' z)| ≤ C := by
    filter_upwards [hu, hu'] with z hz hz'
    exact (abs_sub _ _).trans (add_le_add (be_le hN.rail hb hz) (be_le hN'.rail hb' hz'))
  -- the barrier excludes the bad points and infinity
  have hno : ¬Tendsto (fun z => bars (insert (P q).re Bad) (N z) + bars (insert (P' q).re Bad') (N' z))
      𝒰 atTop := fun ht => by
    have h2 := (ht.const_mul_atTop hε).eventually_ge_atTop C
    obtain ⟨z, hz1, hz2, hz3⟩ := (h2.and (hbound.and hbad)).exists
    exact hz3 (hz2.trans (hz1.trans (by linarith)))
  have n1 : ∀ x : ℝ, Tendsto N 𝒰 (𝓝 (x : ℂ)) → x ∉ insert (P q).re Bad := fun x hx hm => by
    refine hno (tendsto_atTop_mono' _ ?_ (bars_blow hu (Or.inl ⟨x, hm, hx⟩)))
    filter_upwards [hu'] with z hz
    have := bars_nonneg (insert (P' q).re Bad') hz
    linarith
  have n2 : ∀ x : ℝ, Tendsto N' 𝒰 (𝓝 (x : ℂ)) → x ∉ insert (P' q).re Bad' := fun x hx hm => by
    refine hno (tendsto_atTop_mono' _ ?_ (bars_blow hu' (Or.inl ⟨x, hm, hx⟩)))
    filter_upwards [hu] with z hz
    have := bars_nonneg (insert (P q).re Bad) hz
    linarith
  have hlim : ∃ x : ℝ, Tendsto N 𝒰 (𝓝 (x : ℂ)) := by
    rcases ultra_dich 𝒰 N with h2 | ⟨ζ, h2⟩
    · refine absurd (tendsto_atTop_mono' _ ?_ (bars_blow (B := insert (P q).re Bad) hu
        (Or.inr h2))) hno
      filter_upwards [hu'] with z hz
      have := bars_nonneg (insert (P' q).re Bad') hz
      linarith
    · refine ⟨ζ.re, ?_⟩
      rwa [← hN.ch.lim_real (fun z hz => (hO hz).1) hp hle h2]
  have hlim' : ∃ y : ℝ, Tendsto N' 𝒰 (𝓝 (y : ℂ)) := by
    rcases ultra_dich 𝒰 N' with h2 | ⟨ζ, h2⟩
    · refine absurd (tendsto_atTop_mono' _ ?_ (bars_blow (B := insert (P' q).re Bad') hu'
        (Or.inr h2))) hno
      filter_upwards [hu] with z hz
      have := bars_nonneg (insert (P q).re Bad) hz
      linarith
    · refine ⟨ζ.re, ?_⟩
      rwa [← hN'.ch.lim_real (fun z hz => (hO hz).2) hp' hle h2]
  obtain ⟨x, hx⟩ := hlim
  obtain ⟨y, hy⟩ := hlim'
  have hx1 := n1 x hx
  have hy1 := n2 y hy
  rw [Finset.mem_insert, not_or] at hx1 hy1
  have e1 := (be_lim (c := c) hN.rail hb hx1.2 hx1.1).comp (tendsto_nhdsWithin_iff.2 ⟨hx, hu⟩)
  have e2 := (be_lim (c := c) hN'.rail hb' hy1.2 hy1.1).comp (tendsto_nhdsWithin_iff.2 ⟨hy, hu'⟩)
  have e3 := (e1.sub e2).abs
  rw [hm.bv 𝒰 hle hx hy hx1.2 hy1.2 hx1.1 hy1.1, sub_self, abs_zero] at e3
  obtain ⟨z, hz1, hz2, hz3, hz4⟩ := ((e3.eventually (gt_mem_nhds hη)).and
    (hbad.and (hu.and hu'))).exists
  refine hz2 ((show |be c P b (N z) - be c P' b' (N' z)| ≤ η from le_of_lt hz1).trans ?_)
  have h5 := bars_nonneg (insert (P q).re Bad) hz3
  have h6 := bars_nonneg (insert (P' q).re Bad') hz4
  have : 0 ≤ ε * (bars (insert (P q).re Bad) (N z) + bars (insert (P' q).re Bad') (N' z)) := by
    positivity
  linarith

end IGBlueprint.Lib.Wid.N11_1FinRail
