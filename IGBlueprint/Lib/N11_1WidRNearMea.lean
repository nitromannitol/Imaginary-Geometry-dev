import IGBlueprint.Lib.N11_1RepNearRai
import IGBlueprint.Lib.N11_1RepNearGat
import IGBlueprint.Lib.N11_1FinTop
import IGBlueprint.Lib.N11_1FinClose
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N11_1WidRNearRai
import IGBlueprint.Lib.N11_1WidRNearGat
import IGBlueprint.Lib.N11_1WidTop
import IGBlueprint.Lib.N11_1WidClose

/-! # Node 11.1 for wider gates, `Near`: the mean of a record in one gate -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open Filter
open Topology
open Set
open Metric
open InnerProductSpace
open scoped NNReal ENNReal
open IGBlueprint.Lib.N11_1FinCov (box box_mono isOpen_box)
open IGBlueprint.Lib.N11_1FinRail hiding E E_deriv E_im E_top Gt Gt.Fd Gt.casesOn Gt.ch Gt.eq
  Gt.gated Gt.maps Gt.mk Gt.rail Gt.rec Gt.recOn Lft Lft.arg Lft.casesOn Lft.cont Lft.le Lft.low
  Lft.mk Lft.rail Lft.rec Lft.recOn Lft.top Pq_real Rail Rail.casesOn Rail.cont Rail.diff Rail.dpos
  Rail.flip Rail.inj Rail.mk Rail.mono Rail.nonneg Rail.rdiff Rail.real Rail.real0 Rail.rec
  Rail.recOn Rail.rf_neg Rail.rinj Rail.up Rails Rails.bv Rails.casesOn Rails.good Rails.mk
  Rails.rec Rails.recOn Rails.top ball_cell' ball_sub ball_wide be_lim be_rail bot_tall box_tall
  box_wide conj_low ct ct_inn deriv_turn duo_E exists_levels inn inn_box inn_convex lft_harm log_E
  lowBox low_tall mn_harm mn_rail neg_E q_box q_low rail_ne rail_ne_q real_box reg_bot reg_top
  rf_diff seg_low sp sp_acc sp_lim sp_lim' sp_mem tall top_path top_tall turn turn_box turn_diff
  turn_im turn_re turn_tall turn_turn turned_lim up_mem v2_rail
open IGBlueprint.Lib.Wid.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo hiding center_box ct_center gate_pt gate_rail gf gf_eq gf_mem gp
  gp_up mem_nearby nc_gf place_eq rect_eq withRails_eq zn
open IGBlueprint.Lib.Wid.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs hiding CapDensity Finish Row Start Starts Starts.bij Starts.bij'
  Starts.casesOn Starts.cont Starts.gen Starts.map Starts.mk Starts.rec Starts.recOn Starts.wall
  Starts.word Starts.zero exists_lft gp_maps initial joint lf nearby_congr obs pushT slab slab_box
open IGBlueprint.Lib.Wid.N11_1FinDefs

namespace IGBlueprint.Lib.Wid.N11_1RepNear

open IGBlueprint.Lib.N11_1RepNear

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib.N11_1Rep hiding Bank Law Law.casesOn Law.half Law.mk Law.off Law.prob Law.rec
  Law.recOn Law.run Near Read Unif bankMatch bankMeans bank_quiet core_closure core_cont core_half
  core_zero f_cont f_nc inj_f off_zero tr tr_bij tr_spec trace_core trace_phys trace_zero whole wn
  wn_H
open IGBlueprint.Lib.Wid.N11_1Rep

variable {n : ℕ} {P : Partition n} {N : ℕ} {B δ k : ℝ} {e : Curve} {K : Measure HField} {m : ℂ → ℝ}

/-- The bound of the mean in a gate. -/
def CE (k B : ℝ) : ℝ := lam k * (1 + B) + |chi k| * KW

/-- The mean in a gate: harmonic, bounded, with the boundary values of the word at the rails. -/
structure Gm (k B : ℝ) (P : Partition n) (i : Fin n) (E : ℂ → ℝ) (τ : ℝ) : Prop where
  harm : HarmonicOnNhd E (box J 0 Hh)
  le : ∀ z ∈ box J 0 Hh, |z.re| ≤ 18 / 5 → |E z| ≤ CE k B
  low : ∀ p : ℂ, p.re ∈ J → p.im = 0 → Tendsto E (𝓝[box J 0 Hh] p) (𝓝 (P.d.w.heights k (gp P i p).re))
  top : ∀ p : ℂ, p.re ∈ J → p.im = Hh → Tendsto E (𝓝[box J 0 Hh] p)
    (𝓝 (P.d.w.heights k (gp P i p).re - chi k * τ))

/-- The value of the lift at the upper rail. -/
theorem exists_top (h : P.valid N B δ) (i : Fin n) : ∃ τ : ℝ, (τ = Real.pi ∨ τ = -Real.pi) ∧
    ∀ p : ℂ, p.re ∈ J → p.im = Hh → Tendsto (lf P i) (𝓝[box J 0 Hh] p) (𝓝 τ) := by
  have hR := gp_rail h i
  have h0 := fun (x' : ℝ) (hx' : x' ∈ J) => Lft.top hR (lf_spec h i) box_J_ne hx'
  have hr : ∀ p : ℂ, p.im = Hh → p = ((p.re : ℝ) : ℂ) + iH := fun p hp =>
    Complex.ext (by simp) (by simpa using hp)
  set g : ℝ → ℝ := fun x => (gp P i ((x : ℂ) + iH)).re with hg
  have hgc : ContinuousOn g J := by
    refine Complex.continuous_re.comp_continuousOn (hR.cont.comp (by fun_prop) fun x hx => ?_)
    exact top_tall hx
  have hne : ∀ x ∈ J, g x ≠ (gp P i ((0 : ℝ) : ℂ)).re := fun x hx e => by
    have h1 : gp P i ((x : ℂ) + iH) = gp P i ((0 : ℝ) : ℂ) := Complex.ext e (by
      rw [hR.real _ (by simpa using hx) (by simp), hR.real _ (by simpa using box_J_ne) (by simp)])
    have h2 := congrArg Complex.im (hR.inj (top_tall hx) (bot_tall box_J_ne) h1)
    simp at h2
  have hconn : IsPreconnected (g '' J) := isPreconnected_Ioo.image g hgc
  have hsgn : ∀ x ∈ J, (g x < (gp P i ((0 : ℝ) : ℂ)).re ↔ g 0 < (gp P i ((0 : ℝ) : ℂ)).re) := fun x hx => by
    have h1 := hconn.ordConnected
    have h2 := mem_image_of_mem g hx
    have h3 := mem_image_of_mem g box_J_ne
    have hno : (gp P i ((0 : ℝ) : ℂ)).re ∉ g '' J := fun ⟨y, hy, e⟩ => hne y hy e
    constructor
    · intro h4
      by_contra h5
      exact hno (h1.out h2 h3 ⟨h4.le, not_lt.1 h5⟩)
    · intro h4
      by_contra h5
      exact hno (h1.out h3 h2 ⟨h4.le, not_lt.1 h5⟩)
  refine ⟨if g 0 < (gp P i ((0 : ℝ) : ℂ)).re then Real.pi else -Real.pi, by split_ifs <;> simp, fun p h1 h2 => ?_⟩
  have h3 := h0 p.re h1
  rw [← hr p h2] at h3
  convert h3 using 2
  have h4 := hsgn p.re h1
  rw [hg] at h4
  simp only [← hr p h2] at h4
  simp only [h4, hg]

theorem gate_mean (h : P.valid N B δ) (hL : Law k P e K m) (i : Fin n) {τ : ℝ}
    (hτ : ∀ p : ℂ, p.re ∈ J → p.im = Hh → Tendsto (lf P i) (𝓝[box J 0 Hh] p) (𝓝 τ)) :
    Gm k B P i (Ei k P m i) τ := by
  obtain ⟨st, T, -, -, hc, hm, -⟩ := hL.run
  have hR := gp_rail h i
  have hlf := lf_spec h i
  have hbo : IsOpen (box J 0 Hh) := isOpen_box isOpen_J 0 Hh
  have hmiss : ∀ z ∈ tall, pt (gp P i z) ∉ (N11_1FinCur.cutE st T).trace := fun z hz => by
    rw [← hc]; exact gate_miss h hL.off i hz
  set S := off (N11_1FinCur.cutE st T) with hS
  have hSo : IsOpen S := isOpen_ofc _
  have hgS : ∀ z ∈ box J 0 Hh, gp P i z ∈ S := fun z hz => ⟨gp_up h i hz, hmiss z (box_tall hz)⟩
  have hrt : ∀ p : ℂ, p.re ∈ J → (p.im = 0 ∨ p.im = Hh) → p ∈ tall := fun p h1 h2 =>
    ⟨h1, by rcases h2 with h | h <;> rw [h] <;> norm_num⟩
  have hreal : ∀ p : ℂ, p.re ∈ J → (p.im = 0 ∨ p.im = Hh) → gp P i p = (((gp P i p).re : ℝ) : ℂ) := fun p h1 h2 =>
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact hR.real p h1 h2)
  -- the boundary values of the mean
  have hbv : ∀ p : ℂ, p.re ∈ J → (p.im = 0 ∨ p.im = Hh) →
      Tendsto (fun z => m (gp P i z)) (𝓝[box J 0 Hh] p) (𝓝 (P.d.w.heights k (gp P i p).re)) := fun p h1 h2 => by
    have ht := hrt p h1 h2
    have h3 := hmiss p ht
    rw [hreal p h1 h2] at h3
    have h4 : (gp P i p).re ∉ P.d.w.marks := by
      obtain ⟨s, x, -, e1, e2⟩ := gate_rail h i h1 h2
      have : gp P i p = x := by show value _ = _; rw [e1]; rfl
      rw [this]; simpa using e2
    have h5 := (N7_1F.mean_spec k P.d.w).2.2 _ h4
    have h6 : Tendsto (gp P i) (𝓝[box J 0 Hh] p) (𝓝[S] (((gp P i p).re : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using hgS z hz⟩
      rw [← hreal p h1 h2]
      exact (hR.cont p ht).mono box_tall
    have h7 := ((hm.calm _ h3).add (h5.mono_left (nhdsWithin_mono _ fun z (hz : z ∈ S) => hz.1))).comp h6
    simpa [Function.comp_def] using h7
  refine ⟨fun z hz => ?_, fun z hz hx => ?_, fun p h1 h2 => ?_, fun p h1 h2 => ?_⟩
  · have h1 : HarmonicAt (fun z => m (gp P i z)) z := N4_1.harmonicAt_comp (hm.harm _ (hgS z hz))
      (hR.diff.analyticAt (hbo.mem_nhds hz))
    exact h1.sub ((lft_harm hR hlf z hz).const_smul (c := chi k))
  · -- the bound
    set O := connectedComponentIn S (gp P i rCenter) with hO
    have hgO : ∀ z ∈ box J 0 Hh, gp P i z ∈ O := fun z hz => by
      have h1 : IsPreconnected (gp P i '' box J 0 Hh) :=
        (convex_box (convex_Ioo _ _) 0 Hh).isPreconnected.image _ hR.diff.continuousOn
      exact h1.subset_connectedComponentIn (mem_image_of_mem _ center_box)
        (by rintro _ ⟨w, hw, rfl⟩; exact hgS w hw) (mem_image_of_mem _ hz)
    obtain ⟨Y, b, l, Bad, ht, hs⟩ := hm.side _ (hgS _ center_box)
    have hOo : IsOpen O := hSo.connectedComponentIn
    have hfree : ∀ p : ℂ, p.re ∈ J → (p.im = 0 ∨ p.im = Hh) → _ := fun p h1 h2 =>
      hs.free (gp P i p).re (by
        rw [← hreal p h1 h2]
        have h3 : gp P i p ∈ closure (gp P i '' box J 0 Hh) :=
          ((hR.cont p (hrt p h1 h2)).mono box_tall).mem_closure_image (tall_closure (hrt p h1 h2))
        exact closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hgO w hw) h3) (by
          have := hmiss p (hrt p h1 h2)
          rwa [hreal p h1 h2] at this)
    obtain ⟨Pt, hPt, he⟩ := rail_ext (Y := Y) hR hgO hs.diff hs.bij.injOn (fun z hz => hs.bij.mapsTo hz)
      fun p h1 h2 => by
        obtain ⟨-, r, hr, h3, Yh, h4, h5, h6, h7⟩ := hfree p h1 h2
        exact ⟨r, Yh, ⟨hr, h4, h5, h6, h7, fun z hz => hs.bij.mapsTo (h3 hz)⟩, h3⟩
    have hLt := lft_ext (l := l) hR he hgO hOo hs.diff hs.lift.1 hs.lift.2 hlf fun p h1 h2 => (hfree p h1 (Or.inl h2)).1
    have h1 := hLt.le hPt hz hx
    have h2 := (hs.dat B fun s r hr => (h.2.1 s).2 r hr).le _ (hs.bij.mapsTo (hgO z hz))
    have e1 : Ei k P m i z = b (Y (gp P i z)) - chi k * (l (gp P i z) + lf P i z) := by
      unfold Ei
      rw [hs.eq _ (hgO z hz)]; ring
    rw [e1, CE]
    refine (abs_sub _ _).trans (add_le_add h2 ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  · have h4 := hlf.rail p.re h1
    have : p = ((p.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h2)
    rw [← this] at h4
    have h3 := (hbv p h1 (Or.inl h2)).sub (h4.const_mul (chi k))
    rw [mul_zero, sub_zero] at h3
    exact h3
  · exact (hbv p h1 (Or.inr h2)).sub ((hτ p h1 h2).const_mul (chi k))

end IGBlueprint.Lib.Wid.N11_1RepNear
