import IGBlueprint.Lib.N72_7FinAcnMea
import IGBlueprint.Lib.N72_7FinAcnFull
import IGBlueprint.Lib.N72_7FinAcnSeg
import IGBlueprint.Lib.N72_7FinAbvAsm
import IGBlueprint.Lib.N5_2FinP
import IGBlueprint.Lib.N63_6FinSeg
import IGBlueprint.S04Local

/-!
# Node 72.7, `AbsNear`: the two launches

`LA`: the half disc in the coordinate of the walk with constant data; `LB`: the same half disc in the outward coordinate of a chord. `exists_read`: node 4.1 gives one map
`G` from the field to the curve for `LA`, and `beg_full`: the same map serves each `LB`. `flat_full`: the walk with constant data begins with the curve read by `G`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest
open IGBlueprint.Lib.N72_3Fin (Fit T)

variable {p : ConeProfile} {ρ τ : ℝ} {w : Word}

/-- The turn of the walk. -/
def c0 (p : ConeProfile) : ℝ := Side.left.θ * chi (dual p.K)

theorem read_gt (hp : Fit p) (hc : crit p.K < p.c) {b : Steps} {y : ℝ} (hy : b.value y = beta p) (s : Side) : -2 < b.reading (dual p.K) Side.left.θ s y := by
  have h1 := height_mem hp hc
  have hl : 0 < lam (dual p.K) := by linarith [h1.1, h1.2]
  have e : b.value y + Side.left.θ * chi (dual p.K) = beta p + π / 2 * chi (dual p.K) := by
    rw [hy]; congr 2; simp [Side.θ, Side.sign]
  unfold Steps.reading
  rw [e]
  have h3 := (lt_div_iff₀ hl).2 (show -1 * lam (dual p.K) < beta p + π / 2 * chi (dual p.K) by linarith [h1.1])
  have h4 := (div_lt_iff₀ hl).2 (show beta p + π / 2 * chi (dual p.K) < 1 * lam (dual p.K) by linarith [h1.2])
  cases s <;> simp only [Side.sign, mul_div_assoc] <;> linarith

/-! ### The data of the chord near its end -/

theorem near_value (h0 : 0 < ρ) (h1 : ρ < 1) (hC : Clean p w ρ τ) {x : ℝ} (hx : |x| < 1/2) (hx0 : x ≠ 0) : (w.outerSteps p.K).value (et ρ τ x).re = beta p := by
  have h2 := abs_lt.1 hx
  refine (hC.2 x ⟨h2.1, h2.2⟩ hx0 _ ?_).2
  have h3 : kh ρ τ (pt (x : ℂ)) = pt (et ρ τ x) := kh_et (by simp) (by rw [Complex.norm_real]; exact hx)
  exact h3.trans (congrArg pt ((et_sym h0 h1 hC.1).real_eq hx))

theorem near_zero (h0 : 0 < ρ) (h1 : ρ < 1) (hC : Clean p w ρ τ) (s : Side) : ∀ᶠ z in 𝓝[>] (0:ℝ), (w.outerSteps p.K).value (s.sign * z) = beta p := by
  have hs := et_sym h0 h1 hC.1
  have hO : IsOpen (et ρ τ '' ball 0 (1/2)) := SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball hs.diff hs.inj
  have h2 : Tendsto (fun z : ℝ => ((s.sign * z : ℝ) : ℂ)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun z : ℝ => ((s.sign * z : ℝ) : ℂ) := Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)
    simpa using this.tendsto 0
  have h3 := h2.eventually (hO.mem_nhds ⟨0, mem_ball_self (by norm_num), hs.zero⟩)
  filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with z h4 h5
  obtain ⟨u, hu, e⟩ := h4
  have h6 := N72_2Fin.Leg.sym_not_real hs hu (by rw [e, Complex.ofReal_im])
  have h7 : u = ((u.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h6])
  have h8 : |u.re| < 1/2 := (Complex.abs_re_le_norm u).trans_lt (mem_ball_zero_iff.1 hu)
  have h9 : u.re ≠ 0 := fun h => by
    rw [h7, h, Complex.ofReal_zero, hs.zero] at e
    have := Complex.ofReal_eq_zero.1 e.symm
    exact mul_ne_zero (N7_3Fin.sign_ne s) (ne_of_gt h5) this
  have h10 := near_value h0 h1 hC h8 h9
  rwa [← h7, e, Complex.ofReal_re] at h10

/-! ### The launches -/

/-- The word of the path of the walk with constant data. -/
def w0 (p : ConeProfile) : Word := (tw (dual p.K) Side.left.θ (flat p)).word (dual p.K) 0 0

/-- The word of the first path of the walk from the target. -/
def w1 (p : ConeProfile) (w : Word) : Word := (tw (dual p.K) Side.left.θ (w.outerSteps p.K)).word (dual p.K) 0 0

def N0 : Nest := nst (1/8) (1/4) (3/8)

theorem N0_valid : N0.valid := nst_valid (by norm_num) (by norm_num) (by norm_num)

def LA (p : ConeProfile) : Launch := lau (w0 p) (fun z => z) fun _ => 0

def LB (p : ConeProfile) (w : Word) (ρ τ : ℝ) : Launch := lau (w1 p w) (et ρ τ) (ea ρ τ)

theorem id_sym : Sym (1/2) fun z => z where
  pos := by norm_num
  diff := differentiableOn_id
  inj := injOn_id _
  real := fun x _ => by simp
  up := fun _ _ h => h
  zero := rfl

theorem id_lift : Lift (ball 0 (1/2)) (fun z : ℂ => z) fun _ => 0 := ⟨continuousOn_const, fun z _ => by
  rw [show deriv (fun z : ℂ => z) z = 1 from deriv_id z]; exact ⟨one_ne_zero, by simp [cis]⟩⟩

theorem w0_legal (hp : Fit p) (hc : crit p.K < p.c) : (w0 p).legal := by
  have hk := N47_2Fin.dual_flowing hp.1.1
  obtain ⟨S, hS, h1⟩ := tw_heights (θ := Side.left.θ) hk.1 (flat_valid p)
  exact ⟨N5_2.word_ordered _ _ _ _, fun s r hr => cum_gt hk.1 (N5_2.word_ordered _ _ _ _) hS h1 hr (Eventually.of_forall fun z => read_gt hp hc rfl s)⟩

theorem w1_ready (hp : Fit p) (hc : crit p.K < p.c) (h0 : 0 < ρ) (h1 : ρ < 1) (hC : Clean p w ρ τ) : (w1 p w).ready :=
  (tw_ready (N47_2Fin.dual_flowing hp.1.1).1 (N47_2Fin.outerSteps_valid _ _) fun s => (near_zero h0 h1 hC s).mono fun _ h => read_gt hp hc h s).1

theorem w0_ready (hp : Fit p) (hc : crit p.K < p.c) : (w0 p).ready :=
  N42_1Fin.ready_iff.2 ⟨(w0_legal hp hc).1, fun s => (w0_legal hp hc).2 s 0 le_rfl⟩

theorem LA_valid (hp : Fit p) (hc : crit p.K < p.c) : (LA p).valid N0 := lau_valid id_sym (by norm_num) (by norm_num) (w0_ready hp hc) id_lift

theorem LB_valid (hp : Fit p) (hc : crit p.K < p.c) (h0 : 0 < ρ) (h1 : ρ < 1) (hC : Clean p w ρ τ) : (LB p w ρ τ).valid N0 :=
  lau_valid (et_sym h0 h1 hC.1) (by norm_num) (by norm_num) (w1_ready hp hc h0 h1 hC) (ea_lift h0 h1 hC.1)

theorem LAB_match (hp : Fit p) (h0 : 0 < ρ) (h1 : ρ < 1) (hC : Clean p w ρ τ) : (LA p).matchesOn N0 (dual p.K) (LB p w ρ τ) := by
  refine lau_matches (R := 1/2) (by norm_num) id_lift (fun _ _ => rfl) (ea_lift h0 h1 hC.1) (fun x hx => ea_real h0 h1 hC.1 hx) _ fun x hx => ?_
  exact N72_2Fin.Leg.match_steps (tw_valid (flat_valid p)) (tw_valid (N47_2Fin.outerSteps_valid _ _)) id_sym (et_sym h0 h1 hC.1) (F := ∅) finite_empty
    (fun x hx hx0 _ => congrArg (· + Side.left.θ * chi (dual p.K)) (near_value h0 h1 hC hx hx0).symm) (N47_2Fin.dual_flowing hp.1.1).1 (hx.trans (by norm_num))

/-! ### The map from the field to the curve -/

theorem exists_read (hp : Fit p) (hc : crit p.K < p.c) : ∃ G : Fld cap → Curve, Measurable G ∧ (LA p).agreement N0 (dual p.K) G := by
  have h41 : Local41 (dual p.K) := (IGBlueprint.n4_1 _ (N47_2Fin.dual_flowing hp.1.1).1).1
  have hv := LA_valid hp hc
  obtain ⟨-, G, g1, g2, -⟩ := h41 N0 _ _ N0_valid hv hv (lau_matches (R := 1/2) (by norm_num) id_lift (fun _ _ => rfl) id_lift (fun _ _ => rfl) _
    fun x _ => ⟨Iff.rfl, fun _ => rfl⟩)
  exact ⟨G, g1, g2⟩

/-- **The same map serves each chord.** -/
theorem LB_agree (hp : Fit p) (hc : crit p.K < p.c) (h0 : 0 < ρ) (h1 : ρ < 1) (hC : Clean p w ρ τ) {G : Fld cap → Curve} (hG : Measurable G)
    (h : (LA p).agreement N0 (dual p.K) G) : (LB p w ρ τ).agreement N0 (dual p.K) G := by
  have hk := (N47_2Fin.dual_flowing hp.1.1).1
  have h41 : Local41 (dual p.K) := (IGBlueprint.n4_1 _ hk).1
  have hA := LA_valid hp hc
  have hB := LB_valid hp hc h0 h1 hC
  exact N4_1.agreement_transfer hG (h41 _ _ _ N0_valid hA hB (LAB_match hp h0 h1 hC)).1 (N4_1.experiment_aemeasurable N0_valid hA hk)
    (N4_1.experiment_aemeasurable N0_valid hB hk) h

theorem field_shift {f : ℂ → ℂ} {a : ℂ → ℝ} (hf : Sym (1/2) f) (ha : Lift (ball 0 (1/2)) f a) (χ c : ℝ) (g : HField) :
    coordField cap f a χ (shift g c) = shift (coordField cap f a χ g) c :=
  N21_2.pullAdd_shift_window (U := hWin) (V := cap) (hf.diff.mono cap_sub) (hf.inj.mono cap_sub) (fun z hz => hf.up z (cap_sub hz) (cap_im hz))
    (continuousOn_const.mul (ha.1.mono cap_sub)) g c

/-- **For each legal word the curve read by `G` begins the walk from the target.** -/
theorem beg_full (hp : Fit p) (hc : crit p.K < p.c) (h0 : 0 < ρ) (h1 : ρ < 1) (hw : w.legal) (hC : Clean p w ρ τ) {G : Fld cap → Curve} (hG : Measurable G)
    (h : (LA p).agreement N0 (dual p.K) G) : ∀ᵐ g ∂w.field p.K, ((w, τ), g) ∈ Beg p.K (c0 p) ρ G := by
  have hK : 4 < p.K := hp.1.1
  have hk := N47_2Fin.dual_flowing hK
  have hb := N47_2Fin.outerSteps_valid p.K w
  have hB := LB_agree hp hc h0 h1 hC hG h
  have hr := w1_ready hp hc h0 h1 hC
  have hpm : (w.outerSteps p.K).permits (dual p.K) [foreverTurn Side.left.θ .left] := N47_2Fin.permits_mono (outer_permits' hK hw) (N47_2Fin.side_sub .left)
  have a1 : ∀ᵐ g ∂(w1 p w).field (dual p.K), G ((LB p w ρ τ).localField N0 (dual p.K) g) = (LB p w ρ τ).segment N0 (graphPath (dual p.K) (w1 p w) g) :=
    ae_graph hk.1 hr.1 (Q := fun x => G ((LB p w ρ τ).localField N0 (dual p.K) x.2) = (LB p w ρ τ).segment N0 x.1) hB.1
  rw [show (w1 p w).field (dual p.K) = _ from (tw_law hb hk.1).symm] at a1
  have a2 : ∀ᵐ g ∂(w.outerSteps p.K).law, G ((LB p w ρ τ).localField N0 (dual p.K) (shift g (c0 p))) =
      (LB p w ρ τ).segment N0 (graphPath (dual p.K) (w1 p w) (shift g (c0 p))) := ae_of_ae_map (shift_meas _).aemeasurable a1
  have a3 := first_prefix hk hb (N47_2Fin.side_valid .left) hpm fun s => (near_zero h0 h1 hC s).mono fun _ h => read_gt hp hc h s
  have a4 := N42_1Fin.ae_path hk hb (N47_2Fin.side_valid .left) hpm
  have a5 := (a2.and (a3.and a4))
  rw [← N56_9Fin.out_law] at a5
  filter_upwards [ae_of_ae_map (N56_9Fin.meas_out _).aemeasurable a5] with g hg _
  obtain ⟨b1, b2, b3⟩ := hg
  have hT : N42_1Fin.Tame (twk p.K .left ((w, τ), g)) := by
    have := (b3.st (N42_1Fin.bound (w.outerSteps p.K) [foreverTurn Side.left.θ .left])).tame
    rwa [← N42_1Fin.result_eq hk (N47_2Fin.side_valid .left).2.2 b3] at this
  set X := graphPath (dual p.K) (w1 p w) (shift (centeredOut (dual p.K) g) (c0 p))
  have hXp : X.Prefix (twk p.K .left ((w, τ), g)) := b2
  have hX0 : X.run 0 = pt 0 := by
    obtain ⟨t, ht, e⟩ := hXp
    have := N17_1Fin.part_run (twk p.K .left ((w, τ), g)) ht (u := 0) ⟨le_rfl, zero_le_one⟩
    rw [e, mul_zero] at this
    exact this.trans hT.start
  have hXH : X.trace ⊆ closure half := (N72_2Fin.Leg.trace_mono hXp).trans hT.sub
  obtain ⟨s1, s2, -⟩ := seg_spec (et_sym h0 h1 hC.1) (r₁ := 1/8) (r₂ := 1/4) (r₃ := 3/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr (ea_lift h0 h1 hC.1) hX0 hXH
  have e : zc p.K (c0 p) ρ G ((w, τ), g) = (lau (w1 p w) (et ρ τ) (ea ρ τ)).segment (nst (1/8) (1/4) (3/8)) X := by
    refine Eq.trans ?_ b1
    show G (shift (rd (dual p.K) ρ τ (centeredOut (dual p.K) g)) (c0 p)) = G (coordField cap (et ρ τ) (ea ρ τ) (chi (dual p.K)) (shift (centeredOut (dual p.K) g) (c0 p)))
    rw [field_shift (et_sym h0 h1 hC.1) (ea_lift h0 h1 hC.1)]
    unfold rd; rw [ct_eq hC.1]
  rw [e]
  refine ⟨s1.trans ?_, StrongMarkov.prefix_trans (s2 (kh ρ τ) fun z hz => kh_et hz.1 (hz.2.trans_lt (by norm_num))) hXp⟩
  rintro _ ⟨z, hz, rfl⟩
  exact N4_5.pt_mem_closure_half hz.1

/-- **The walk with constant data.** It is a simple chord, the curve read by `G` is an initial part, stays in the closed half disc of radius `1/8`, and reaches its arc. -/
theorem flat_full (hp : Fit p) (hc : crit p.K < p.c) {G : Fld cap → Curve} (h : (LA p).agreement N0 (dual p.K) G) :
    ∀ᵐ g ∂(flat p).law, (wlk p g).Simple ∧ halfChord (wlk p g) ∧ (G (shift (restrictField cap g) (c0 p))).trace ⊆ pt '' cdisk (1/8) ∧
      (G (shift (restrictField cap g) (c0 p))).Prefix (wlk p g) ∧ ¬ (G (shift (restrictField cap g) (c0 p))).trace ⊆ pt '' ball 0 (1/8) := by
  have hk := N47_2Fin.dual_flowing hp.1.1
  have hl := w0_legal hp hc
  have a1 : ∀ᵐ g ∂(w0 p).field (dual p.K), G ((LA p).localField N0 (dual p.K) g) = (LA p).segment N0 (graphPath (dual p.K) (w0 p) g) :=
    ae_graph hk.1 hl.1 (Q := fun x => G ((LA p).localField N0 (dual p.K) x.2) = (LA p).segment N0 x.1) h.1
  rw [show (w0 p).field (dual p.K) = _ from (tw_law (flat_valid p) hk.1).symm] at a1
  have a2 : ∀ᵐ g ∂(flat p).law, G ((LA p).localField N0 (dual p.K) (shift g (c0 p))) = (LA p).segment N0 (graphPath (dual p.K) (w0 p) (shift g (c0 p))) :=
    ae_of_ae_map (shift_meas _).aemeasurable a1
  filter_upwards [a2, first_chord hk (flat_valid p) lft_valid (flat_permits hp hc) (fun s => Eventually.of_forall fun z => read_gt hp hc rfl s) hl] with g b1 b2
  obtain ⟨b2, b3, b4⟩ := b2
  have e0 : graphPath (dual p.K) (w0 p) (shift g (c0 p)) = wlk p g := b2.symm
  have b4' : halfChord (wlk p g) := b4
  rw [e0] at b1
  obtain ⟨s1, s2, s3⟩ := seg_spec id_sym (r₁ := 1/8) (r₂ := 1/4) (r₃ := 3/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (w0_ready hp hc) id_lift b4'.1 b4'.2.2
  have e : G (shift (restrictField cap g) (c0 p)) = (lau (w0 p) (fun z => z) fun _ => 0).segment (nst (1/8) (1/4) (3/8)) (wlk p g) := by
    refine Eq.trans ?_ b1
    show _ = G (coordField cap (fun z => z) (fun _ => 0) (chi (dual p.K)) (shift g (c0 p)))
    rw [field_shift id_sym id_lift]
    congr 2
    rw [← N27_3Fin.pullAdd_self (fun z hz => cap_im hz)]
    exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun _ _ => by simp) g
  rw [e]
  refine ⟨b3, b4, s1, ?_, s3 b4'.2.1⟩
  have := s2 id fun _ _ => rfl
  rwa [N1_1.map_id] at this

end IGBlueprint.Lib.N72_7Fin.Acn
