import IGBlueprint.Lib.N72_7FinCcnBeg
import IGBlueprint.Lib.N72_7FinCcpAsm

/-!
# Node 72.7, `CcpNear`: the first case, both walks begin as flow lines

If the reading of `h` for the left bank is above `-2`, node 4.1 gives one map from the field in the half disc to the curve, for the corner data and for each clean word.
(ADAPTED COPY of `N72_7FinAcnNea` with the corner data for the constant data.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Ccn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest
open IGBlueprint.Lib.N72_7Fin.Acn

variable {p : ConeProfile} {h ρ τ k R : ℝ} {w : Word}

theorem sym_sign {Q : ℂ → ℂ} (hQ : Sym R Q) {x : ℝ} (hx : |x| < R) : (Q x).re < 0 ↔ x < 0 := by
  have h0 : (0:ℝ) ∈ {x : ℝ | |x| < R} := by show |(0:ℝ)| < R; rw [abs_zero]; exact hQ.pos
  have := hQ.strictMono.lt_iff_lt (show x ∈ {x : ℝ | |x| < R} from hx) h0
  simpa [hQ.zero] using this

theorem corner_sign {x y : ℝ} (h1 : x < 0 ↔ y < 0) : (cornerSteps k h).value x = (cornerSteps k h).value y := by
  show (if x < 0 then h else _) = if y < 0 then h else _
  simp only [h1]

/-- All readings of the corner data are above `-2`. -/
def Live (k h : ℝ) : Prop := ∀ s : Side, ∀ z : ℝ, 0 < z → -2 < (cornerSteps k h).reading k Side.left.θ s (s.sign * z)

theorem live_of (hk : 0 < k) (hh : -2 < -1 + Side.left.sign * (h + π / 2 * chi k) / lam k) : Live k h := by
  intro s z hz
  unfold Steps.reading
  rw [left_θ]
  cases s
  · rw [show (cornerSteps k h).value (Side.left.sign * z) = h from ite_eq_left (by simp only [Side.sign]; linarith)]; exact hh
  · rw [show (cornerSteps k h).value (Side.right.sign * z) = wallHeight k from ite_eq_right (by simp only [Side.sign]; linarith), wall_right hk]; norm_num

/-! ### The data of the chord near its end -/

theorem near_value (h0 : 0 < ρ) (h1 : ρ < 1) (hC : CorClean p h w ρ τ) {x : ℝ} (hx : |x| < 2) (hx0 : x ≠ 0) :
    (ct4 ρ τ x).re ∉ (w.outerSteps p.K).changes ∧ (w.outerSteps p.K).value (ct4 ρ τ x).re = (cornerSteps (dual p.K) h).value x := by
  have hx4 : |x| < 4 := hx.trans (by norm_num)
  refine hC.2 x (abs_lt.1 hx) hx0 _ ?_
  have h3 : kc ρ τ (pt (x : ℂ)) = pt (ct4 ρ τ x) := kc_ct (Complex.ofReal_im x).ge (by rw [Complex.norm_real]; exact hx4)
  exact h3.trans (congrArg pt ((ct4_sym h0 h1 hC.1).real_eq hx4))

theorem near_zero (h0 : 0 < ρ) (h1 : ρ < 1) (hC : CorClean p h w ρ τ) (s : Side) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), (w.outerSteps p.K).value (s.sign * z) = (cornerSteps (dual p.K) h).value (s.sign * z) := by
  have hs := (ct4_sym h0 h1 hC.1).mono (r := 2) (by norm_num) (by norm_num)
  have hO : IsOpen (ct4 ρ τ '' ball 0 2) := SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball hs.diff hs.inj
  have h2 : Tendsto (fun z : ℝ => ((s.sign * z : ℝ) : ℂ)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun z : ℝ => ((s.sign * z : ℝ) : ℂ) := Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)
    simpa using this.tendsto 0
  have h3 := h2.eventually (hO.mem_nhds ⟨0, mem_ball_self (by norm_num), hs.zero⟩)
  filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with z h4 h5
  obtain ⟨u, hu, e⟩ := h4
  have h6 := N72_2Fin.Leg.sym_not_real hs hu (by rw [e, Complex.ofReal_im])
  have h7 : u = ((u.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h6])
  have h8 : |u.re| < 2 := (Complex.abs_re_le_norm u).trans_lt (mem_ball_zero_iff.1 hu)
  have h9 : u.re ≠ 0 := fun h => by
    rw [h7, h, Complex.ofReal_zero, hs.zero] at e
    have := Complex.ofReal_eq_zero.1 e.symm
    exact mul_ne_zero (N7_3Fin.sign_ne s) (ne_of_gt h5) this
  have h10 := (near_value h0 h1 hC h8 h9).2
  have h11 := sym_sign hs h8
  rw [← h7, e, Complex.ofReal_re] at h10 h11
  rw [h10]; exact corner_sign h11.symm

theorem near_read (hL : Live (dual p.K) h) (h0 : 0 < ρ) (h1 : ρ < 1) (hC : CorClean p h w ρ τ) (s : Side) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), -2 < (w.outerSteps p.K).reading (dual p.K) Side.left.θ s (s.sign * z) := by
  filter_upwards [near_zero h0 h1 hC s, self_mem_nhdsWithin] with z h2 h3
  have := hL s z h3
  unfold Steps.reading at this ⊢
  rwa [h2]

/-! ### The launches -/

/-- The word of the path from the corner. -/
def w0 (k h : ℝ) : Word := (tw k Side.left.θ (cornerSteps k h)).word k 0 0

def N0 : Nest := nst 1 (3/2) 2

theorem N0_valid : N0.valid := nst_valid (by norm_num) (by norm_num) (by norm_num)

def LA (k h : ℝ) : Launch := lau (w0 k h) (fun z => z) fun _ => 0

def LB (p : ConeProfile) (w : Word) (ρ τ : ℝ) : Launch := lau (w1 p w) (ct4 ρ τ) (ca4 ρ τ)

theorem id_sym : Sym 4 fun z => z where
  pos := by norm_num
  diff := differentiableOn_id
  inj := injOn_id _
  real := fun x _ => by simp
  up := fun _ _ h => h
  zero := rfl

theorem id_lift : Lift (ball 0 4) (fun z : ℂ => z) fun _ => 0 := ⟨continuousOn_const, fun z _ => by
  rw [show deriv (fun z : ℂ => z) z = 1 from deriv_id z]; exact ⟨one_ne_zero, by simp [cis]⟩⟩

theorem w0_legal (hk : 0 < k) (hL : Live k h) : (w0 k h).legal := by
  obtain ⟨S, hS, h1⟩ := tw_heights (θ := Side.left.θ) hk (corner_valid (k := k) (h := h))
  exact ⟨N5_2.word_ordered _ _ _ _, fun s r hr => cum_gt hk (N5_2.word_ordered _ _ _ _) hS h1 hr
    (by filter_upwards [self_mem_nhdsWithin] with z hz using hL s z (lt_of_le_of_lt hr hz))⟩

theorem w0_ready (hk : 0 < k) (hL : Live k h) : (w0 k h).ready := N42_1Fin.ready_iff.2 ⟨(w0_legal hk hL).1, fun s => (w0_legal hk hL).2 s 0 le_rfl⟩

theorem w1_ready (hK : 4 < p.K) (hL : Live (dual p.K) h) (h0 : 0 < ρ) (h1 : ρ < 1) (hC : CorClean p h w ρ τ) : (w1 p w).ready :=
  (tw_ready (N47_2Fin.dual_flowing hK).1 (N47_2Fin.outerSteps_valid _ _) fun s => near_read hL h0 h1 hC s).1

theorem LA_valid (hk : 0 < k) (hL : Live k h) : (LA k h).valid N0 := lau_valid id_sym (by norm_num) (by norm_num) (w0_ready hk hL) id_lift

theorem LB_valid (hK : 4 < p.K) (hL : Live (dual p.K) h) (h0 : 0 < ρ) (h1 : ρ < 1) (hC : CorClean p h w ρ τ) : (LB p w ρ τ).valid N0 :=
  lau_valid (ct4_sym h0 h1 hC.1) (by norm_num) (by norm_num) (w1_ready hK hL h0 h1 hC) (ca4_lift h0 h1 hC.1)

theorem LAB_match (hK : 4 < p.K) (h0 : 0 < ρ) (h1 : ρ < 1) (hC : CorClean p h w ρ τ) : (LA (dual p.K) h).matchesOn N0 (dual p.K) (LB p w ρ τ) := by
  refine lau_matches (R := 4) (by norm_num) id_lift (fun _ _ => rfl) (ca4_lift h0 h1 hC.1) (fun x hx => ca4_real h0 h1 hC.1 hx) _ fun x hx => ?_
  exact N72_2Fin.Leg.match_steps (R := 2) (tw_valid corner_valid) (tw_valid (N47_2Fin.outerSteps_valid _ _)) (id_sym.mono (by norm_num) (by norm_num))
    ((ct4_sym h0 h1 hC.1).mono (by norm_num) (by norm_num)) (F := ∅) finite_empty
    (fun x hx hx0 _ => congrArg (· + Side.left.θ * chi (dual p.K)) (near_value h0 h1 hC hx hx0).2.symm) (N47_2Fin.dual_flowing hK).1 hx

/-! ### The map from the field to the curve -/

theorem exists_read (hk : 0 < k) (hL : Live k h) : ∃ G : Fld mw → Curve, Measurable G ∧ (LA k h).agreement N0 k G := by
  have h41 : Local41 k := (IGBlueprint.n4_1 _ hk).1
  have hv := LA_valid hk hL
  obtain ⟨-, G, g1, g2, -⟩ := h41 N0 _ _ N0_valid hv hv (lau_matches (R := 4) (by norm_num) id_lift (fun _ _ => rfl) id_lift (fun _ _ => rfl) _
    fun x _ => ⟨Iff.rfl, fun _ => rfl⟩)
  exact ⟨G, g1, g2⟩

theorem LB_agree (hK : 4 < p.K) (hL : Live (dual p.K) h) (h0 : 0 < ρ) (h1 : ρ < 1) (hC : CorClean p h w ρ τ) {G : Fld mw → Curve} (hG : Measurable G)
    (hA : (LA (dual p.K) h).agreement N0 (dual p.K) G) : (LB p w ρ τ).agreement N0 (dual p.K) G := by
  have hk := (N47_2Fin.dual_flowing hK).1
  have h41 : Local41 (dual p.K) := (IGBlueprint.n4_1 _ hk).1
  have hA' := LA_valid hk hL
  have hB := LB_valid hK hL h0 h1 hC
  exact N4_1.agreement_transfer hG (h41 _ _ _ N0_valid hA' hB (LAB_match hK h0 h1 hC)).1 (N4_1.experiment_aemeasurable N0_valid hA' hk)
    (N4_1.experiment_aemeasurable N0_valid hB hk) hA

theorem field_shift {f : ℂ → ℂ} {a : ℂ → ℝ} (hf : Sym 4 f) (ha : Lift (ball 0 4) f a) (χ c : ℝ) (g : HField) :
    coordField mw f a χ (shift g c) = shift (coordField mw f a χ g) c :=
  N21_2.pullAdd_shift_window (U := hWin) (V := mw) (hf.diff.mono mw_sub) (hf.inj.mono mw_sub) (fun z hz => hf.up z (mw_sub hz) (mw_im hz))
    (continuousOn_const.mul (ha.1.mono mw_sub)) g c

/-- **For each clean legal word the curve read by `G` begins the walk from the target.** -/
theorem live_beg (hK : 4 < p.K) (hL : Live (dual p.K) h) (h0 : 0 < ρ) (h1 : ρ < 1) (hw : w.legal) (hC : CorClean p h w ρ τ) {G : Fld mw → Curve} (hG : Measurable G)
    (hA : (LA (dual p.K) h).agreement N0 (dual p.K) G) : ∀ᵐ g ∂w.field p.K, ((w, τ), g) ∈ Beg p.K (c0 p) ρ G := by
  have hk := N47_2Fin.dual_flowing hK
  have hb := N47_2Fin.outerSteps_valid p.K w
  have hB := LB_agree hK hL h0 h1 hC hG hA
  have hr := w1_ready hK hL h0 h1 hC
  have hpm : (w.outerSteps p.K).permits (dual p.K) [foreverTurn Side.left.θ .left] := N47_2Fin.permits_mono (outer_permits' hK hw) (N47_2Fin.side_sub .left)
  have a1 : ∀ᵐ g ∂(w1 p w).field (dual p.K), G ((LB p w ρ τ).localField N0 (dual p.K) g) = (LB p w ρ τ).segment N0 (graphPath (dual p.K) (w1 p w) g) :=
    ae_graph hk.1 hr.1 (Q := fun x => G ((LB p w ρ τ).localField N0 (dual p.K) x.2) = (LB p w ρ τ).segment N0 x.1) hB.1
  rw [show (w1 p w).field (dual p.K) = _ from (tw_law hb hk.1).symm] at a1
  have a2 : ∀ᵐ g ∂(w.outerSteps p.K).law, G ((LB p w ρ τ).localField N0 (dual p.K) (shift g (c0 p))) =
      (LB p w ρ τ).segment N0 (graphPath (dual p.K) (w1 p w) (shift g (c0 p))) := ae_of_ae_map (shift_meas _).aemeasurable a1
  have a3 := first_prefix hk hb (N47_2Fin.side_valid .left) hpm fun s => near_read hL h0 h1 hC s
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
  obtain ⟨s1, s2, -⟩ := seg_spec (ct4_sym h0 h1 hC.1) (r₁ := 1) (r₂ := 3/2) (r₃ := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr (ca4_lift h0 h1 hC.1) hX0 hXH
  have e : zc p.K (c0 p) ρ G ((w, τ), g) = (lau (w1 p w) (ct4 ρ τ) (ca4 ρ τ)).segment (nst 1 (3/2) 2) X := by
    refine Eq.trans ?_ b1
    show G (shift (rc (dual p.K) ρ τ (centeredOut (dual p.K) g)) (c0 p)) = G (coordField mw (ct4 ρ τ) (ca4 ρ τ) (chi (dual p.K)) (shift (centeredOut (dual p.K) g) (c0 p)))
    rw [field_shift (ct4_sym h0 h1 hC.1) (ca4_lift h0 h1 hC.1)]
    unfold rc; rw [ct_eq hC.1]
  rw [e]
  refine ⟨s1.trans ?_, StrongMarkov.prefix_trans (s2 (kc ρ τ) fun z hz => kc_ct hz.1 (hz.2.trans_lt (by norm_num))) hXp⟩
  rintro _ ⟨z, hz, rfl⟩
  exact N4_5.pt_mem_closure_half hz.1

/-- **The walk from the corner** begins with the curve which is read by `G`. -/
theorem live_start (hk : flowing k) (hL : Live k h) (hP : (cornerSteps k h).permits k [foreverTurn Side.left.θ .left]) {G : Fld mw → Curve}
    (hA : (LA k h).agreement N0 k G) :
    ∀ᵐ g ∂(cornerSteps k h).law, Start (G (shift (restrictField mw g) (Side.left.θ * chi k))) (cornerWalk k h g) := by
  have hl := w0_legal hk.1 hL
  have hb : (cornerSteps k h).valid := corner_valid
  have a1 : ∀ᵐ g ∂(w0 k h).field k, G ((LA k h).localField N0 k g) = (LA k h).segment N0 (graphPath k (w0 k h) g) :=
    ae_graph hk.1 hl.1 (Q := fun x => G ((LA k h).localField N0 k x.2) = (LA k h).segment N0 x.1) hA.1
  rw [show (w0 k h).field k = _ from (tw_law hb hk.1).symm] at a1
  have a2 : ∀ᵐ g ∂(cornerSteps k h).law, G ((LA k h).localField N0 k (shift g (Side.left.θ * chi k))) =
      (LA k h).segment N0 (graphPath k (w0 k h) (shift g (Side.left.θ * chi k))) := ae_of_ae_map (shift_meas _).aemeasurable a1
  filter_upwards [a2, first_chord hk hb (N47_2Fin.side_valid .left) hP
    (fun s => by filter_upwards [self_mem_nhdsWithin] with z hz using hL s z hz) hl] with g b1 b2
  obtain ⟨b2, b3, b4⟩ := b2
  have ew : (Outward.result k (cornerSteps k h) [foreverTurn Side.left.θ .left] g).state.past = cornerWalk k h g := by rw [left_θ]; rfl
  rw [ew] at b2 b4
  have e0 : graphPath k (w0 k h) (shift g (Side.left.θ * chi k)) = cornerWalk k h g := b2.symm
  rw [e0] at b1
  obtain ⟨s1, s2, s3⟩ := seg_spec id_sym (r₁ := 1) (r₂ := 3/2) (r₃ := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (w0_ready hk.1 hL) id_lift b4.1 b4.2.2
  have e : G (shift (restrictField mw g) (Side.left.θ * chi k)) = (lau (w0 k h) (fun z => z) fun _ => 0).segment (nst 1 (3/2) 2) (cornerWalk k h g) := by
    refine Eq.trans ?_ b1
    show _ = G (coordField mw (fun z => z) (fun _ => 0) (chi k) (shift g (Side.left.θ * chi k)))
    rw [field_shift id_sym id_lift]
    congr 2
    rw [← N27_3Fin.pullAdd_self (fun z hz => mw_im hz)]
    exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun _ _ => by simp) g
  rw [e]
  refine ⟨s1, ?_, s3 b4.2.1, b4.1⟩
  have := s2 id fun _ _ => rfl
  rwa [N1_1.map_id] at this

end IGBlueprint.Lib.N72_7Fin.Ccn
