import IGBlueprint.Lib.N63_6FinTpb
import IGBlueprint.Lib.N63_6FinTwo
import IGBlueprint.Lib.N13_2FinCls
import IGBlueprint.Lib.N43_1FinCov
import IGBlueprint.Lib.N4_1Refl

/-!
# Node 63.6: the transition between two slits with the same curve in a window

`Duo`: two slits whose curves are the images of one set in the window. `Duo.same`: the two outer components correspond.
`Duo.exists_ext`: the transition, read in the symmetric domain of the first slit, extends continuously to the real points; by reflection
it is a symmetric chart up to a translation (`refl_sym`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (Hc)

/-- The upper half of the unit disk with its real points. -/
def Up : Set ℂ := {u | u ∈ ball (0:ℂ) 1 ∧ 0 ≤ u.im}

theorem half_up : halfDisk 1 ⊆ Up := fun _ h => ⟨h.2, le_of_lt h.1⟩

theorem up_closure : Up ⊆ closure (halfDisk 1) := fun u hu => by
  have h1 : u ∈ closure H := by
    have h6 : closure (QuantumZipper.H) = QuantumZipper.Hbar := cl_H
    exact h6.symm ▸ hu.2
  exact mem_closure_iff.2 fun o ho hvo => by
    obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := mem_closure_iff.1 h1 _ (ho.inter isOpen_ball) ⟨hvo, hu.1⟩
    exact ⟨y, hy1, hy3, hy2⟩

/-- **Reflection of a real chart of the upper half-disk.** -/
theorem refl_sym {e : ℂ → ℂ} (hc : ContinuousOn e Up) (hd : DifferentiableOn ℂ e (halfDisk 1)) (hm : MapsTo e (halfDisk 1) H)
    (hi : InjOn e (halfDisk 1)) (hr : ∀ u ∈ ball (0:ℂ) 1, u.im = 0 → (e u).im = 0) :
    ∃ h : ℂ → ℂ, EqOn h e Up ∧ N5_2Fin.Sym 1 (fun z => h z - h 0) := by
  have z0 : ((0:ℝ):ℂ) = 0 := ofReal_zero
  obtain ⟨h, h1, h2, h3⟩ := N4_1.reflection_conj e 0 1 one_pos (by rw [z0]; exact hc) (by
    rw [z0]; exact hd.mono fun u hu => ⟨hu.2, hu.1⟩) (by rw [z0]; exact hr)
  rw [z0] at h1 h2 h3
  have hup : ∀ u ∈ ball (0:ℂ) 1, 0 < u.im → 0 < (h u).im := fun u hu hi' => by
    rw [h2 u hu hi'.le]; exact hm ⟨hi', hu⟩
  have hre : ∀ u ∈ ball (0:ℂ) 1, u.im = 0 → (h u).im = 0 := fun u hu hi' => by rw [h2 u hu hi'.ge]; exact hr u hu hi'
  have hdn : ∀ u ∈ ball (0:ℂ) 1, u.im < 0 → (h u).im < 0 := fun u hu hi' => by
    have h4 : 0 < (conj u).im := by rw [conj_im]; linarith
    have h5 : conj u ∈ ball (0:ℂ) 1 := by rw [mem_ball_zero_iff, norm_conj]; exact mem_ball_zero_iff.1 hu
    have h6 : 0 < (e (conj u)).im := hm ⟨h4, h5⟩
    rw [h3 u hu hi', conj_im]; linarith
  have hiA : ∀ u ∈ ball (0:ℂ) 1, ∀ v ∈ ball (0:ℂ) 1, 0 < u.im → h u = h v → u = v := fun u hu v hv hi' he => by
    have h4 := hup u hu hi'
    have h5 : 0 < v.im := by
      rw [he] at h4
      rcases lt_trichotomy v.im 0 with h6 | h6 | h6
      · exact absurd (hdn v hv h6) (not_lt.2 h4.le)
      · exact absurd (hre v hv h6) h4.ne'
      · exact h6
    rw [h2 u hu hi'.le, h2 v hv h5.le] at he
    exact hi ⟨hi', hu⟩ ⟨h5, hv⟩ he
  have hopen : ∀ s ⊆ ball (0:ℂ) 1, IsOpen s → IsOpen (h '' s) := by
    refine ((h1.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball _ _).isPreconnected).resolve_left ?_
    rintro ⟨c, hcst⟩
    have a1 : (((1/2:ℝ):ℂ) * I) ∈ ball (0:ℂ) 1 := by rw [mem_ball_zero_iff, norm_mul, norm_I, norm_real]; norm_num
    have a2 : (((1/3:ℝ):ℂ) * I) ∈ ball (0:ℂ) 1 := by rw [mem_ball_zero_iff, norm_mul, norm_I, norm_real]; norm_num
    have h4 := hiA _ a1 _ a2 (by simp) ((hcst _ a1).trans (hcst _ a2).symm)
    have h5 := congrArg Complex.im h4
    simp at h5
  have hconj : ∀ u ∈ ball (0:ℂ) 1, h (conj u) = conj (h u) := fun u hu => by
    have hu' : conj u ∈ ball (0:ℂ) 1 := by rw [mem_ball_zero_iff, norm_conj]; exact mem_ball_zero_iff.1 hu
    rcases lt_trichotomy u.im 0 with h4 | h4 | h4
    · rw [h3 u hu h4, conj_conj, h2 _ hu' (by rw [conj_im]; linarith)]
    · rw [conj_eq_iff_im.2 h4, conj_eq_iff_im.2 (hre u hu h4)]
    · rw [h3 _ hu' (by rw [conj_im]; linarith), conj_conj, h2 u hu h4.le]
  have hinj : InjOn h (ball 0 1) := by
    intro u hu v hv he
    rcases lt_trichotomy u.im 0 with h4 | h4 | h4
    · have hu' : conj u ∈ ball (0:ℂ) 1 := by rw [mem_ball_zero_iff, norm_conj]; exact mem_ball_zero_iff.1 hu
      have hv' : conj v ∈ ball (0:ℂ) 1 := by rw [mem_ball_zero_iff, norm_conj]; exact mem_ball_zero_iff.1 hv
      have h5 := hiA _ hu' _ hv' (by rw [conj_im]; linarith) (by rw [hconj u hu, hconj v hv, he])
      exact (starRingEnd ℂ).injective h5
    · by_cases h5 : v.im = 0
      · by_contra hne
        have hd0 : 0 < dist u v := dist_pos.2 hne
        set ε := dist u v / 2
        have o1 := hopen (ball 0 1 ∩ ball u ε) inter_subset_left (isOpen_ball.inter isOpen_ball)
        have o2 := hopen (ball 0 1 ∩ ball v ε) inter_subset_left (isOpen_ball.inter isOpen_ball)
        have m1 : h u ∈ h '' (ball 0 1 ∩ ball u ε) ∩ h '' (ball 0 1 ∩ ball v ε) :=
          ⟨⟨u, ⟨hu, mem_ball_self (half_pos hd0)⟩, rfl⟩, ⟨v, ⟨hv, mem_ball_self (half_pos hd0)⟩, he.symm⟩⟩
        have m2 : h u ∈ closure H := by
          have h6 : closure (QuantumZipper.H) = QuantumZipper.Hbar := cl_H
          exact h6.symm ▸ (hre u hu h4).ge
        obtain ⟨_, ⟨⟨p, hp, rfl⟩, ⟨q, hq, e2⟩⟩, hpH⟩ := mem_closure_iff.1 m2 _ (o1.inter o2) m1
        have h7 : 0 < p.im := by
          have h8 : 0 < (h p).im := hpH
          rcases lt_trichotomy p.im 0 with h6 | h6 | h6
          · exact absurd (hdn p hp.1 h6) (not_lt.2 h8.le)
          · exact absurd (hre p hp.1 h6) h8.ne'
          · exact h6
        have h8 := hiA p hp.1 q hq.1 h7 e2.symm
        rw [← h8] at hq
        have h9 := dist_triangle_left u v p
        have h10 := mem_ball.1 hp.2
        have h11 := mem_ball.1 hq.2
        have h12 : ε + ε = dist u v := add_halves _
        linarith
      · have h6 := hre u hu h4
        rw [he] at h6
        rcases lt_or_gt_of_ne h5 with h7 | h7
        · exact absurd h6 (hdn v hv h7).ne
        · exact absurd h6 (hup v hv h7).ne'
    · exact hiA u hu v hv h4 he
  have h00 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  refine ⟨h, fun u hu => h2 u hu.1 hu.2, one_pos, h1.sub_const _, fun u hu v hv he => hinj hu hv (sub_left_injective he), fun y hy => ?_,
    fun u hu hi' => ?_, sub_self _⟩
  · have h4 := hre y (by rw [mem_ball_zero_iff, norm_real]; exact hy) (ofReal_im y)
    rw [sub_im, h4, hre 0 h00 (by simp), sub_zero]
  · rw [sub_im, hre 0 h00 (by simp), sub_zero]; exact hup u hu hi'

/-- Two slits with the same curve in a window. -/
structure Duo (G G' f f' : ℂ → ℂ) (U U' T T' Z : Set ℂ) (x x' w w' ρ r : ℝ) : Prop where
  W : Gc G
  W' : Gc G'
  S : Slc f U T x w
  S' : Slc f' U' T' x' w'
  h0 : 0 < ρ
  h1 : ρ < r
  h2 : r < 2
  hZ : Z ⊆ hd ρ
  hT : T = G '' Z
  hT' : T' = G' '' Z

namespace Duo

variable {G G' f f' : ℂ → ℂ} {U U' T T' Z : Set ℂ} {x x' w w' ρ r : ℝ} (D : Duo G G' f f' U U' T T' Z x x' w w' ρ r)
include D

theorem symm : Duo G' G f' f U' U T' T Z x' x w' w ρ r := ⟨D.W', D.W, D.S', D.S, D.h0, D.h1, D.h2, D.hZ, D.hT', D.hT⟩

theorem tsub : T ⊆ G '' hd ρ := by rw [D.hT]; exact image_mono D.hZ

theorem hρ : ρ < 2 := D.h1.trans D.h2

/-- **The outer components correspond.** -/
theorem same {q : ℂ} (hq : q ∈ halfDisk 2) (hU : G q ∈ U) : G' q ∈ U' := by
  set e := QuantumZipper.CA.univalentOPH isOpen_ball D.W.hol D.W.inj
  have he : ∀ q ∈ ball (0:ℂ) 2, e.symm (G q) = q := fun q hq =>
    QuantumZipper.CA.univalentOPH_symm_apply_apply isOpen_ball D.W.hol D.W.inj hq
  have hec : ContinuousOn e.symm (G '' ball 0 2) :=
    (QuantumZipper.CA.differentiableOn_univalentOPH_symm isOpen_ball D.W.hol D.W.inj).continuousOn
  have hD2 : halfDisk 2 ⊆ ball (0:ℂ) 2 := inter_subset_right
  have h1 : IsPreconnected (e.symm '' (U ∩ G '' halfDisk 2)) :=
    (part_conn D.W D.S D.h0 D.hρ D.tsub D.hρ le_rfl).image _ (hec.mono (inter_subset_right.trans (image_mono hD2)))
  have hsub : e.symm '' (U ∩ G '' halfDisk 2) ⊆ {q | q ∈ halfDisk 2 ∧ G q ∈ U} := by
    rintro _ ⟨_, ⟨h2, q, hq, rfl⟩, rfl⟩
    rw [he q (hD2 hq)]; exact ⟨hq, h2⟩
  have h2 : IsPreconnected (G' '' (e.symm '' (U ∩ G '' halfDisk 2))) :=
    h1.image _ (D.W'.hol.continuousOn.mono fun q hq => hD2 (hsub hq).1)
  refine D.S'.comp _ h2 ?_ ?_ ⟨q, ⟨G q, ⟨hU, q, hq, rfl⟩, he q (hD2 hq)⟩, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h3, h4⟩ := hsub hp
    refine ⟨D.W'.up p (hD2 h3) h3.1, fun h => ?_⟩
    rw [D.hT'] at h
    obtain ⟨p', hp', e'⟩ := h
    have h5 := D.W'.inj (hd_two D.hρ (D.hZ hp')) (hD2 h3) e'
    exact (D.S.sub h4).2 (by rw [D.hT, ← h5]; exact ⟨p', hp', rfl⟩)
  · -- a point of the ring
    set p : ℂ := (((ρ + 2) / 2 : ℝ) : ℂ) * I with hp
    have hρ := D.hρ
    have hpn : ‖p‖ = (ρ + 2) / 2 := by rw [hp, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by linarith [D.h0])]
    have hpA : p ∈ Ar ρ 2 := ⟨by rw [hp]; simp; linarith [D.h0], by rw [hpn]; linarith, by rw [hpn]; linarith⟩
    have hpD : p ∈ halfDisk 2 := ⟨hpA.1, mem_ball_zero_iff.2 hpA.2.2⟩
    refine ⟨G' p, ⟨p, ⟨G p, ⟨ring_sub D.W D.S D.h0 hρ D.tsub hρ le_rfl ⟨p, hpA, rfl⟩, p, hpD, rfl⟩, he p (hD2 hpD)⟩, rfl⟩, ?_⟩
    exact ring_sub D.W' D.S' D.h0 hρ D.symm.tsub hρ le_rfl ⟨p, hpA, rfl⟩

/-- The point of the window over a point of the domain. -/
def tt (_ : Duo G G' f f' U U' T T' Z x x' w w' ρ r) (φ : ℂ → ℂ) (hW : Gc G) : ℂ → ℂ := fun u =>
  (QuantumZipper.CA.univalentOPH isOpen_ball hW.hol hW.inj).symm (f (φ u))

variable {φ : ℂ → ℂ} (hφ : BijOn φ (ball 0 1) (Qd f G r)) (hS : N5_2Fin.Sym 1 φ)
include hφ hS

omit hφ D in
theorem phi_up {u : ℂ} (hu : u ∈ Up) : φ u ∈ Hc := by
  rcases hu.2.eq_or_lt with h | h
  · have e : u = ((u.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h])
    rw [e]; exact (hS.real u.re (by have := (abs_re_le_norm u).trans_lt (mem_ball_zero_iff.1 hu.1); exact this)).ge
  · exact (hS.up u hu.1 h).le

theorem tt_spec {u : ℂ} (hu : u ∈ Up) : D.tt φ D.W u ∈ ball (0:ℂ) r ∧ 0 ≤ (D.tt φ D.W u).im ∧ G (D.tt φ D.W u) = f (φ u) := by
  have h1 := hφ.mapsTo hu.1
  have h2 := phi_up hS hu
  rw [mem_qd, fold_eq h2] at h1
  obtain ⟨q, hq, e⟩ := h1
  have hq2 := ball_subset_ball D.h2.le hq
  have h3 : D.tt φ D.W u = q := by
    unfold tt; rw [← e]; exact QuantumZipper.CA.univalentOPH_symm_apply_apply isOpen_ball D.W.hol D.W.inj hq2
  rw [h3]
  exact ⟨hq, (D.W.im_nn hq2).1 (by rw [e]; exact D.S.im _ h2), e⟩

theorem tt_cont : ContinuousOn (D.tt φ D.W) Up := by
  have h1 : ContinuousOn (fun u => f (φ u)) Up :=
    D.S.cont.comp (hS.diff.continuousOn.mono fun u hu => hu.1) fun u hu => phi_up hS hu
  refine (QuantumZipper.CA.differentiableOn_univalentOPH_symm isOpen_ball D.W.hol D.W.inj).continuousOn.comp h1 fun u hu => ?_
  obtain ⟨h2, -, h3⟩ := D.tt_spec hφ hS hu
  exact ⟨_, ball_subset_ball D.h2.le h2, h3⟩

theorem tt_half {u : ℂ} (hu : u ∈ halfDisk 1) : D.tt φ D.W u ∈ halfDisk 2 ∧ G (D.tt φ D.W u) ∈ U := by
  obtain ⟨h1, h2, h3⟩ := D.tt_spec hφ hS (half_up hu)
  have h4 : f (φ u) ∈ U := D.S.bij.mapsTo (hS.up u hu.2 hu.1)
  have h5 := ball_subset_ball D.h2.le h1
  rw [← h3] at h4
  exact ⟨⟨(D.W.im_pos h5).1 (D.S.sub h4).1, h5⟩, h4⟩

theorem tt_diff : DifferentiableOn ℂ (D.tt φ D.W) (halfDisk 1) := by
  have h1 : DifferentiableOn ℂ (fun u => f (φ u)) (halfDisk 1) :=
    D.S.hol.comp (hS.diff.mono fun u hu => hu.2) fun u hu => hS.up u hu.2 hu.1
  refine (QuantumZipper.CA.differentiableOn_univalentOPH_symm isOpen_ball D.W.hol D.W.inj).comp h1 fun u hu => ?_
  obtain ⟨h2, -, h3⟩ := D.tt_spec hφ hS (half_up hu)
  exact ⟨_, ball_subset_ball D.h2.le h2, h3⟩

theorem tt_inj : InjOn (D.tt φ D.W) (halfDisk 1) := fun u hu v hv e => by
  have h1 := (D.tt_spec hφ hS (half_up hu)).2.2
  have h2 := (D.tt_spec hφ hS (half_up hv)).2.2
  rw [e, h2] at h1
  exact hS.inj hv.2 hu.2 (D.S.bij.injOn (hS.up v hv.2 hv.1) (hS.up u hu.2 hu.1) h1) |>.symm

/-- **The transition extends to the real points.** -/
theorem exists_ext : ∃ e : ℂ → ℂ, ContinuousOn e Up ∧ DifferentiableOn ℂ e (halfDisk 1) ∧ MapsTo e (halfDisk 1) H ∧
    InjOn e (halfDisk 1) ∧ (∀ u ∈ ball (0:ℂ) 1, u.im = 0 → (e u).im = 0) ∧ ∀ u ∈ Up, e u ∈ Hc ∧ f' (e u) = G' (D.tt φ D.W u) := by
  set t := D.tt φ D.W
  set F := QuantumZipper.CA.univalentOPH QuantumZipper.isOpen_H D.S'.hol D.S'.bij.injOn
  have hdo : IsOpen (halfDisk 1) := QuantumZipper.isOpen_H.inter isOpen_ball
  have hU' : ∀ u ∈ halfDisk 1, G' (t u) ∈ U' := fun u hu => by
    obtain ⟨h1, h2⟩ := D.tt_half hφ hS hu; exact D.same h1 h2
  have hF : ∀ y ∈ U', F.symm y ∈ H ∧ f' (F.symm y) = y := fun y hy => by
    obtain ⟨v, hv, rfl⟩ := D.S'.bij.surjOn hy
    have h1 : F.symm (f' v) = v := QuantumZipper.CA.univalentOPH_symm_apply_apply QuantumZipper.isOpen_H D.S'.hol D.S'.bij.injOn hv
    rw [h1]; exact ⟨hv, rfl⟩
  set g : ℂ → ℂ := fun u => F.symm (G' (t u))
  have hgm : ∀ u ∈ halfDisk 1, g u ∈ H ∧ f' (g u) = G' (t u) := fun u hu => hF _ (hU' u hu)
  have hgd : DifferentiableOn ℂ g (halfDisk 1) := by
    have h1 : DifferentiableOn ℂ (fun u => G' (t u)) (halfDisk 1) := D.W'.hol.comp (D.tt_diff hφ hS) fun u hu => (D.tt_half hφ hS hu).1.2
    refine (QuantumZipper.CA.differentiableOn_univalentOPH_symm QuantumZipper.isOpen_H D.S'.hol D.S'.bij.injOn).comp h1 fun u hu => ?_
    obtain ⟨v, hv, e⟩ := D.S'.bij.surjOn (hU' u hu); exact ⟨v, hv, e⟩
  have hgi : InjOn g (halfDisk 1) := fun u hu v hv e => by
    have h1 := (hgm u hu).2
    rw [show g u = g v from e, (hgm v hv).2] at h1
    exact (D.tt_inj hφ hS hv hu (D.W'.inj (D.tt_half hφ hS hv).1.2 (D.tt_half hφ hS hu).1.2 h1)).symm
  -- the limits
  have hlim : ∀ u ∈ Up, ∃ v ∈ Hc, f' v = G' (t u) ∧ Tendsto g (𝓝[halfDisk 1] u) (𝓝 v) := by
    intro u hu
    have hb : ball (0:ℂ) 1 ∈ 𝓝 u := isOpen_ball.mem_nhds hu.1
    have hcu : pt u ∈ closure half := N1_1.pt_mem_cl hu.2
    have hNo : pt '' ball (0:ℂ) 1 ∈ 𝓝 (pt u) := (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨u, hu.1, rfl⟩
    have hhN : half ∩ pt '' ball (0:ℂ) 1 = pt '' halfDisk 1 := by
      ext y; constructor
      · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb', e⟩⟩
        rw [OnePoint.coe_injective e] at hb'; exact ⟨a, ⟨ha, hb'⟩, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha.1, rfl⟩, ⟨a, ha.2, rfl⟩⟩
    have hnh : 𝓝[half] (pt u) = map pt (𝓝[halfDisk 1] u) := by
      have h1 : 𝓝[half] (pt u) = 𝓝[pt '' halfDisk 1] (pt u) := by
        rw [← hhN]; exact (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hNo)).symm
      rw [h1]; exact (OnePoint.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq _ _).symm
    have ht : Tendsto (fun a => G' (t a)) (𝓝[halfDisk 1] u) (𝓝 (G' (t u))) := by
      have h1 : ContinuousOn (fun a => G' (t a)) Up := D.W'.hol.continuousOn.comp (D.tt_cont hφ hS) fun a ha =>
        ball_subset_ball D.h2.le (D.tt_spec hφ hS ha).1
      exact (h1 u hu).tendsto.mono_left (nhdsWithin_mono _ half_up)
    obtain ⟨y, hy1, hy2, hy3⟩ := N13_2Fin.cluster (g := atInfinity g) (φ := atInfinity f') (p := pt (G' (t u))) hcu
      (mem_nhdsWithin_of_mem_nhds hNo) (by rw [hhN]; exact N43_1Fin.contOn_atInfinity hdo hgd.continuousOn)
      (by rw [hhN]; rintro _ ⟨a, ha, rfl⟩; exact subset_closure ⟨_, (hgm a ha).1, rfl⟩) D.S'.sph
      (by
        rw [hnh, tendsto_map'_iff]
        refine ((OnePoint.continuous_coe.tendsto _).comp ht).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with a ha
        show pt (G' (t a)) = pt (f' (g a))
        rw [(hgm a ha).2])
      (((D.S'.fib (G' (t u))).image pt).subset fun y hy => by
        obtain ⟨h1, h2⟩ := hy
        induction y using OnePoint.rec with
        | infty => exact absurd h2.symm (OnePoint.coe_ne_infty _)
        | coe v => exact ⟨v, ⟨N6_3Fin.closure_half_coe h1, OnePoint.coe_injective h2⟩, rfl⟩)
    induction y using OnePoint.rec with
    | infty => exact absurd hy2.symm (OnePoint.coe_ne_infty _)
    | coe v =>
      refine ⟨v, N6_3Fin.closure_half_coe hy1, OnePoint.coe_injective hy2, ?_⟩
      rw [hnh, tendsto_map'_iff] at hy3
      exact (OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff (f := g)).2 hy3
  refine ⟨extendFrom (halfDisk 1) g, continuousOn_extendFrom up_closure fun u hu => (hlim u hu).imp fun v hv => hv.2.2, ?_⟩
  have hext : EqOn (extendFrom (halfDisk 1) g) g (halfDisk 1) := fun u hu =>
    extendFrom_eq (subset_closure hu) ((hgd.continuousOn u hu).tendsto)
  have hval : ∀ u ∈ Up, extendFrom (halfDisk 1) g u ∈ Hc ∧ f' (extendFrom (halfDisk 1) g u) = G' (t u) := fun u hu => by
    obtain ⟨v, h1, h2, h3⟩ := hlim u hu
    rw [extendFrom_eq (up_closure hu) h3]; exact ⟨h1, h2⟩
  refine ⟨hgd.congr hext, fun u hu => by rw [hext hu]; exact (hgm u hu).1, fun u hu v hv e => hgi hu hv (by rwa [hext hu, hext hv] at e),
    fun u hu h0 => ?_, hval⟩
  have huU : u ∈ Up := ⟨hu, h0.ge⟩
  obtain ⟨h1, h2⟩ := hval u huU
  refine le_antisymm (not_lt.1 fun h3 => ?_) h1
  have h4 : G' (t u) ∈ U' := by rw [← h2]; exact D.S'.bij.mapsTo h3
  obtain ⟨a1, a2, a3⟩ := D.tt_spec hφ hS huU
  have a4 := ball_subset_ball D.h2.le a1
  have h5 : t u ∈ halfDisk 2 := ⟨(D.W'.im_pos a4).1 (D.S'.sub h4).1, a4⟩
  have h6 := D.symm.same h5 h4
  rw [a3] at h6
  have e : u = ((u.re : ℝ) : ℂ) := Complex.ext rfl (by simp [h0])
  have h7 : φ u = (((φ u).re : ℝ) : ℂ) := by rw [e]; exact hS.real_eq (by have := (abs_re_le_norm u).trans_lt (mem_ball_zero_iff.1 hu); exact this)
  rw [h7] at h6
  exact D.S.rl _ h6

end Duo

end IGBlueprint.Lib.N63_6Fin
