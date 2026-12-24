import IGBlueprint.Lib.N63_3FinASid
import IGBlueprint.Lib.N63_1FinOld

/-!
# Node 63.3: at the switch the ray runs into the wall

`Rct`: one clean host with the simple rays of its list. `wall_near`: near a point of the wall the frontier of the upper disk is the wall, with a clock.
`switchStep`: the ray of the second label is at the switch when the bank is there, and it goes on along the wall of the upper disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (LocArc)
open IGBlueprint.Lib.N28_4Fin (Nice CR)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Rigid Reads)
open IGBlueprint.Lib.N63_1Fin (Pw Phi olS)

variable {d : Host} {s : Side}

/-- One clean host with the simple rays of its list. -/
structure Rct (d : Host) (E : ℕ → Side → PlaneRay) : Prop where
  C : Ctx d
  edg : Edg d
  rays : ∀ i s, Nice (E i s) ∧ ∃ n : ℤ, d.b.ray i s = ((E i s).addIndex n).sequence
  rule : ∀ i i' s a b, N28_4Fin.pos (E i s) (d.b.label i) a = N28_4Fin.pos (E i' s) (d.b.label i') b →
    CR (N28_4Fin.pos (E i s) (d.b.label i)) (N28_4Fin.pos (E i' s) (d.b.label i')) a b
  path : ∀ i s, N28_2Fin.IsPath (Pw d i s)

theorem rct_host (I : Inp) : Every fun d => ∃ E, Rct d E := by
  intro K z L R hK hR
  have h0 : ∀ K, ∃ S : Set Sample, narrow K → Carrier (dual K) S := fun K => by
    by_cases h : narrow K
    · obtain ⟨S, h1⟩ := N62_8Fin.rigidStep (N63_1Fin.dual_flow h); exact ⟨S, fun _ => h1.1⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose S hS using h0
  filter_upwards [ctx_host I K z L R hK hR, edg_host I K z L R hK hR, N63_1Fin.rys_host K z L R hK hR, N63_1Fin.pair_host (S := S) hS K z L R hK hR]
    with h a1 a2 a3 a4 i j hc
  obtain ⟨E, e1, e2⟩ := a3 i j hc
  exact ⟨E, a1 i j hc, a2 i j hc, e1, e2, fun l s => (a4 i j hc l l s s).1⟩

namespace Rct

variable {E : ℕ → Side → PlaneRay} (Q : Rct d E)
include Q

/-- The positions of the ray of the label `l`. -/
theorem pos_eq (l : ℕ) (s : Side) : (ray d l s).pos = N28_4Fin.pos (E l s) (d.b.label l) := by
  obtain ⟨nE, n, hn⟩ := Q.rays l s
  exact (N63_1Fin.Pw_facts nE hn).1

theorem ps_eq (l : ℕ) (s : Side) (r : ℝ) : Ps (ray d l s) r = pt (N28_4Fin.pos (E l s) (d.b.label l) r) := by
  unfold Ps; rw [Q.pos_eq]

theorem loc (l : ℕ) (s : Side) (v : ℝ) : (ray d l s).localArc v := by
  obtain ⟨nE, n, hn⟩ := Q.rays l s
  exact (Q.path l s).arc v (by rw [(N63_1Fin.Pw_facts nE hn).2.1]; exact mem_univ _)

theorem ridge (l : ℕ) (s : Side) : N28_4Fin.Ridge (N28_4Fin.pos (E l s) (d.b.label l)) (d.b.label l) := (Q.rays l s).1.ridge _

theorem wv (s : Side) : ∃ T, Wv d s (N28_4Fin.pos (E d.j s) d.u) T := by
  obtain ⟨T, h1, h2, h3⟩ := N63_1Fin.v_wall Q.C.S (E := E d.j) (Q.rays d.j) s
  exact ⟨T, h1, h2, h3⟩

end Rct

theorem ray_dbl {e : Side} {y : ℝ} (hy : y ∈ e.ray) : 2*y ∈ e.ray ∧ y/2 ∈ e.ray ∧ e.sign * (y/2) < e.sign * y ∧ e.sign * y < e.sign * (2*y) := by
  have h1 : 0 < e.sign * y := hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 0 < e.sign * (2*y); linarith
  · show 0 < e.sign * (y/2); linarith
  · linarith
  · linarith

theorem ray_btw {e : Side} {a b y : ℝ} (ha : a ∈ e.ray) (hb : b ∈ e.ray) (h : y ∈ uIcc a b) : y ∈ e.ray := by
  have h1 : 0 < e.sign * a := ha
  have h2 : 0 < e.sign * b := hb
  show 0 < e.sign * y
  rcases mem_uIcc.1 h with h | h <;> cases e <;> simp only [Side.sign] at h1 h2 ⊢ <;> linarith [h.1, h.2]

/-- A decreasing clock is onto near each of its values. -/
theorem clock_onto {e : Side} {T : ℝ → ℝ} (hT : ContinuousOn T e.ray) (hTa : StrictAntiOn (fun y => e.sign * T y) e.ray) {y : ℝ} (hy : y ∈ e.ray) :
    ∀ᶠ a in 𝓝 (T y), ∃ y' ∈ e.ray, T y' = a := by
  obtain ⟨h1, h2, h3, h4⟩ := ray_dbl hy
  have key : T (2*y) < T y ∧ T y < T (y/2) := by
    cases e with
    | left =>
      simp only [Side.sign] at h3 h4
      have a1 := hTa h1 hy (by linarith : 2*y < y)
      have a2 := hTa hy h2 (by linarith : y < y/2)
      simp only [Side.sign] at a1 a2
      constructor <;> linarith
    | right =>
      simp only [Side.sign] at h3 h4
      have a1 := hTa hy h1 (by linarith : y < 2*y)
      have a2 := hTa h2 hy (by linarith : y/2 < y)
      simp only [Side.sign] at a1 a2
      constructor <;> linarith
  filter_upwards [Ioo_mem_nhds key.1 key.2] with a ha
  have h5 : uIcc (2*y) (y/2) ⊆ e.ray := fun x hx => ray_btw h1 h2 hx
  obtain ⟨y', h6, h7⟩ := intermediate_value_uIcc (hT.mono h5) (show a ∈ uIcc (T (2*y)) (T (y/2)) from
    ⟨(min_le_left _ _).trans ha.1.le, ha.2.le.trans (le_max_right _ _)⟩)
  exact ⟨y', h5 h6, h7⟩

theorem pt_closure {A : Set ℂ} {p : ℂ} : pt p ∈ closure (pt '' A) ↔ p ∈ closure A := by
  have h := OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image A
  rw [h]; exact Iff.rfl

theorem closure_C (C : Ctx d) : closure (onSphere (d.C.window d.z)) ⊆ d.outC '' closure half := by
  have h1 : IsClosed (d.outC '' closure half) := (N63_1Fin.compact_cl.image_of_continuousOn (N63_1Fin.outC_cont C.X)).isClosed
  refine closure_minimal (fun x hx => ?_) h1
  obtain ⟨q, hq, e⟩ := C.X.extC.1.2.2.1.surjOn hx
  exact ⟨exchange q, subset_closure (N63_1Fin.exch_up hq), by show d.inC (exchange (exchange q)) = x; rw [N63_1Fin.exch_exch, e]⟩

theorem invC_cont (C : Ctx d) : ContinuousOn d.invC (d.outC '' closure half) :=
  N14_1.continuousOn_inverseOn N63_1Fin.compact_cl (N63_1Fin.outC_cont C.X) (N63_1Fin.outC_inj C.hc)

theorem invC_out (C : Ctx d) {p : Sph} (hp : p ∈ closure half) : d.invC (d.outC p) = p := by
  obtain ⟨h1, h2⟩ := Ctx.out_inv (d := d) ⟨p, hp, rfl⟩
  exact N63_1Fin.outC_inj C.hc h1 hp h2

/-- **The frontier of the upper disk near a point of the wall.** -/
theorem wall_near (C : Ctx d) {e : Side} {x : ℝ → ℂ} {T : ℝ → ℝ} (hT : ContinuousOn T e.ray) (hx : ∀ y ∈ e.ray, d.outC (realPt y) = pt (x (T y)))
    {y : ℝ} (hy : y ∈ e.ray) {N : Set ℝ} (hN : N ∈ 𝓝 (T y)) :
    ∀ᶠ p in 𝓝 (x (T y)), p ∈ frontier (points (d.C.window d.z)) → p ∈ x '' N := by
  have hro := N63_1Fin.ray_open e
  have h1 : ∀ᶠ y' in 𝓝 y, y' ∈ e.ray ∧ T y' ∈ N := by
    filter_upwards [hro.mem_nhds hy, (hT.continuousAt (hro.mem_nhds hy)) hN] with y' a b using ⟨a, b⟩
  have h2 : ∀ᶠ q in 𝓝 (realPt y), q ≠ pole ∧ ∀ y', q = realPt y' → y' ∈ e.ray ∧ T y' ∈ N := by
    have h3 : ContinuousAt (fun q : Sph => (value q).re) (realPt y) :=
      Complex.continuous_re.continuousAt.comp (WindSwap.continuousAt_value (OnePoint.coe_ne_infty _))
    have h4 : Tendsto (fun q : Sph => (value q).re) (𝓝 (realPt y)) (𝓝 y) := h3
    filter_upwards [h4.eventually h1, isOpen_ne.mem_nhds (show realPt y ≠ pole from OnePoint.coe_ne_infty _)] with q hq hq'
    exact ⟨hq', fun y' e1 => by rw [e1] at hq; exact hq⟩
  have hmem : d.outC (realPt y) ∈ d.outC '' closure half := ⟨_, N7_3Fin.realPt_mem y, rfl⟩
  have h5 := invC_cont C _ hmem
  rw [ContinuousWithinAt, invC_out C (N7_3Fin.realPt_mem y)] at h5
  have h6 := h5.eventually h2
  rw [hx y hy, eventually_nhdsWithin_iff] at h6
  filter_upwards [(OnePoint.continuous_coe.tendsto (x (T y))).eventually h6] with p hp hf
  have hpc : pt p ∈ closure (onSphere (d.C.window d.z)) := pt_closure.2 hf.1
  have hpi := closure_C C hpc
  obtain ⟨g1, g2⟩ := Ctx.out_inv hpi
  have hno : pt p ∉ onSphere (d.C.window d.z) := fun h => by
    obtain ⟨p', h7, h8⟩ := h
    rw [OnePoint.coe_injective h8] at h7
    exact hf.2 (by rw [show interior (points (d.C.window d.z)) = _ from (d.C.window d.z).2.interior_eq]; exact h7)
  have hp := hp hpi
  rcases N7_3Fin.closed_cases g1 with h7 | h7 | ⟨y', h7⟩
  · exact absurd (g2 ▸ N63_1Fin.outC_mem C.X h7) hno
  · exact absurd h7 hp.1
  · obtain ⟨h8, h9⟩ := hp.2 y' h7
    refine ⟨T y', h9, ?_⟩
    have h10 := hx y' h8
    rw [← h7, g2] at h10
    exact (OnePoint.coe_injective h10).symm

/-- The clock of a wall of the lower disk is onto behind each of its values. -/
theorem wv_onto {y : ℝ → ℂ} {T : ℝ → ℝ} (hT : Wv d s y T) {φ : ℝ} (hφ : φ ∈ s.ray) :
    ∀ᶠ r in 𝓝[>] (T φ), ∃ q ∈ s.ray, s.sign * φ < s.sign * q ∧ T q = r := by
  obtain ⟨h1, -, -, h4⟩ := ray_dbl hφ
  have h5 : uIcc φ (2*φ) ⊆ s.ray := fun x hx => ray_btw hφ h1 hx
  filter_upwards [Ioo_mem_nhdsGT (sgn_T hT.mono hφ h1 h4)] with r hr
  obtain ⟨q, h6, h7⟩ := intermediate_value_uIcc (hT.cont.mono h5) (show r ∈ uIcc (T φ) (T (2*φ)) from
    ⟨(min_le_left _ _).trans hr.1.le, hr.2.le.trans (le_max_right _ _)⟩)
  refine ⟨q, h5 h6, ?_, h7⟩
  by_contra hn
  rcases (not_lt.1 hn).eq_or_lt with h8 | h8
  · rw [N63_1Fin.sign_inj h8] at h7; exact hr.1.ne h7
  · have := sgn_T hT.mono (h5 h6) hφ h8
    rw [h7] at this; exact lt_asymm this hr.1

/-- The clock of the old shore is onto before the switch. -/
theorem old_onto {y : ℝ → ℂ} {k : ℝ → ℝ} (hk : Old d s y k) : ∀ᶠ r in 𝓝[<] (k 1), ∃ ρ ∈ Ioo (0 : ℝ) 1, k ρ = r := by
  have hs : Icc (1/2 : ℝ) 1 ⊆ Ioc 0 1 := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have m1 : (1/2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have m2 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  filter_upwards [Ioo_mem_nhdsLT (hk.mono m1 m2 (by norm_num))] with r hr
  obtain ⟨ρ, h1, h2⟩ := intermediate_value_Icc (by norm_num) (hk.cont.mono hs) ⟨hr.1.le, hr.2.le⟩
  refine ⟨ρ, ⟨(hs h1).1, lt_of_le_of_ne h1.2 fun e => ?_⟩, h2⟩
  rw [e] at h2; exact hr.2.ne' h2

/-- **At the switch the ray of the second label runs into the wall.** -/
theorem Rct.switch {E : ℕ → Side → PlaneRay} (Q : Rct d E) (hs : active d s) : ∃ l v, Arr d s (qr d s) 1 l v ∧ Onw d (ray d l s) v := by
  have C := Q.C
  obtain ⟨T, hT⟩ := Q.wv s
  obtain ⟨φ, hφ, hφ'⟩ := phi_foot C Q.edg s
  obtain ⟨k, hk, hk1⟩ := old_of C Q.edg hT hφ'
  obtain ⟨T', c1, c2, c3⟩ := c_wall C (E := E d.i) (Q.rays d.i) s
  obtain ⟨p₁, hp, hp'⟩ := C.foot_real hs
  set y := N28_4Fin.pos (E d.j s) d.u with hy
  set x := N28_4Fin.pos (E d.i s) d.z with hx
  have hry : N28_4Fin.Ridge y d.u := Q.ridge d.j s
  have hrx : N28_4Fin.Ridge x d.z := Q.ridge d.i s
  have hPs : Ps (ray d d.j s) = fun t => pt (y t) := funext fun r => Q.ps_eq d.j s r
  have hin := sw_inc C hry.arc hk
  refine ⟨d.j, k 1, ⟨Q.loc d.j s _, by rw [hPs]; exact hin⟩, ?_⟩
  -- the contact with the wall of the upper disk
  have e1 : pt (y (T φ)) = d.outC (realPt p₁) := by
    rw [← hT.eq φ hφ, ← hφ', ← hp', (N63_1Fin.com_spec C.X C.R (Ctx.foot_cl d s)).2]; rfl
  have e2 : x (T' p₁) = y (T φ) := OnePoint.coe_injective ((c3 p₁ hp).symm.trans e1.symm)
  have key := wall_after hrx.cont hry.cont (hry.arc (T φ)) (Q.rule d.i d.j s _ _ e2) e2
    (C := points (d.C.window d.z)) (fun N hN => wall_near C c1 c3 hp hN) ?_ ?_ (clock_onto c1 c2 hp)
  · rw [← hk1] at key e1
    obtain ⟨v', hv, h1⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 key
    refine ⟨v', hv, fun r hr => ?_⟩
    rw [hPs]
    rcases hr.1.eq_or_lt with rfl | h2
    · exact ⟨p₁, e1⟩
    · obtain ⟨a, ⟨y', h3, rfl⟩, h4⟩ := h1 ⟨h2, hr.2⟩
      exact ⟨y', by rw [c3 y' h3]; exact congrArg pt h4.symm⟩
  · rw [← hk1]
    filter_upwards [old_onto hk] with r ⟨ρ, h1, h2⟩
    refine pt_closure.1 ?_
    rw [← h2, ← hk.eq ρ ⟨h1.1, h1.2.le⟩]
    exact closure_mono (fun z hz => hz.1) (N63_1Fin.outD_cl C.R ((N63_1Fin.olS_ok C.dep s).2.2.2 ⟨ρ, ⟨h1.1.le, h1.2.le⟩, rfl⟩))
  · filter_upwards [wv_onto hT hφ] with r ⟨q, h1, h2, h3⟩ hm
    refine wall_out C Q.edg hφ' hφ h2 ?_
    rw [hT.eq q h1, h3]
    exact ⟨_, hm, rfl⟩

/-- **At the switch the plane ray runs into the wall.** -/
theorem switchStep : SwitchStep := by
  intro I _ K z L R hK hR
  filter_upwards [rct_host I K z L R hK hR] with h a i j hc s hs
  obtain ⟨E, Q⟩ := a i j hc
  exact Q.switch hs

end IGBlueprint.Lib.N63_3Fin
