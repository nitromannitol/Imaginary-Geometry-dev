import IGBlueprint.Lib.N65_4FinIRcv
import IGBlueprint.Lib.N65_4FinIRed
import IGBlueprint.Lib.N65_4FinPAsm

/-!
# Node 65.4, `RideStep`: a ray goes on with the bank at the old lap

`meetStep_of`: `MeetStep` from `ContactStep`. At a contact with the old lap the next bank is at a real point (it is not over the pole, `LapRule'`), before the foot, so its lap
number is positive. `ContactStep` gives the flow stage, `exists_rcv` the receiver with the listed ray of `wall_real` as wall, and `hold_good` the continuation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N28_2Fin (Co neg Fol)
open IGBlueprint.Lib.N62_8Fin (Carried)
open IGBlueprint.Lib.N64_5Fin (Trk)
open IGBlueprint.Lib.N64_3Fin (outChart)
open IGBlueprint.Lib.N65_3Fin (lray)
open QuantumZipper (Hbar)

/-- A clock from the start gives equal initial parts. -/
theorem trk_part {F : SphereMap} {c d : Curve} {x t : ℝ} {χ : ℝ → ℝ} (h : Trk F c 0 x d 0 t χ) (hF : ContinuousOn F c.trace) :
    d.part 0 t = (c.part 0 x).map F := by
  have hx := h.lt
  have ht := h.lt'
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, x * s ∈ Icc (0 : ℝ) x := fun s hs => ⟨mul_nonneg hx.le hs.1, mul_le_of_le_one_right hx.le hs.2⟩
  have h1 : ContinuousOn (fun s : ℝ => c.run (0 + (x - 0) * s)) (Icc 0 1) := ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  have h2 := N47_2Fin.map_ofFun (F := fun s : ℝ => c.run (0 + (x - 0) * s)) (Φ := F) h1 (hF.mono (by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, by rw [sub_zero, zero_add]; exact h.inI (hI s hs), rfl⟩))
  show Curve.ofFun (fun s => d.run (0 + (t - 0) * s)) = (Curve.ofFun fun s => c.run (0 + (x - 0) * s)).map F
  rw [h2]
  refine (N62_7Fin.ofFun_reparam (g := fun s => d.run (0 + (t - 0) * s)) (φ := fun s => χ (x * s) / t)
    ((N17_2Window.continuous_run _).comp (by fun_prop)).continuousOn ⟨?_, ?_, ?_⟩ fun s hs => ?_).symm
  · intro a ha b hb hab
    exact div_le_div_of_nonneg_right (h.mono.monotoneOn (hI a ha) (hI b hb) (mul_le_mul_of_nonneg_left hab hx.le)) ht.le
  · intro s hs
    have h3 := h.maps (hI s hs)
    exact ⟨div_nonneg h3.1 ht.le, (div_le_one ht).2 h3.2⟩
  · intro r hr
    obtain ⟨y, hy, e⟩ := h.surj (r := t * r) ⟨mul_nonneg ht.le hr.1, mul_le_of_le_one_right ht.le hr.2⟩
    refine ⟨y / x, ⟨div_nonneg hy.1 hx.le, (div_le_one hx).2 hy.2⟩, ?_⟩
    show χ (x * (y / x)) / t = r
    rw [mul_div_cancel₀ _ hx.ne', e, mul_div_cancel_left₀ _ ht.ne']
  · show d.run (0 + (t - 0) * (χ (x * s) / t)) = F (c.run (0 + (x - 0) * s))
    rw [sub_zero, zero_add, sub_zero, zero_add, mul_div_cancel₀ _ ht.ne', h.run _ (hI s hs)]

variable {d : Fusion} {s : Side} {p q : ℝ} {χ κ ψ : ℝ → ℝ}

/-- **A time before the foot as a time of the lift of the next bank.** At a contact the lap number is positive. -/
theorem Split.time (S : Split d s p q χ κ ψ) (h : Two d) {t : ℝ} (ht : t ∈ Ioo 0 q) : ∃ x ∈ Ioo (0 : ℝ) 1,
    (parentArm (low d) s).run t = coverOut Complex.I ((joined (low d) s).run x) ∧
    (parentArm (low d) s).part 0 t = ((joined (low d) s).part 0 x).map (coverOut Complex.I) ∧
    ((parentArm (low d) s).run t ∉ half → 0 < lapOf ((Fusion.side d).toRight ((joined (low d) s).run x))) := by
  set e := (Fusion.side d).orient s with he
  have hlo : Facts (low d) := h.next
  have hb := N65_3Fin.before_mem h.base.glue e
  have e1 : rootedArm d e = (joined (low d) s).map (Fusion.side d).toRight := by
    show (intrinsic d ((Fusion.side d).orient e)).map _ = _
    rw [h.eq, he, N65_3Fin.orient_orient]
  obtain ⟨j1, -, -, -, -⟩ := joined_bank hlo.pos hlo.glue hlo.rooted s
  obtain ⟨φ', hφ', -⟩ := hlo.clock s
  obtain ⟨ρ, hρ⟩ := Trk.of_map j1 (F := (Fusion.side d).toRight) (N63_6Fin.cont_toRight _).continuousOn fun x _ y _ e' => by
    rw [← right_right (Fusion.side d) x, e', right_right]
  rw [← e1] at hρ
  obtain ⟨b, hb', rfl⟩ := S.cov.surjO ht
  obtain ⟨x, hx, rfl⟩ := hρ.surjO (r := b) ⟨hb'.1, hb'.2.trans_le hb.2⟩
  have hcov := S.cov.sub S.cov.mL ⟨hb'.1.le, hb'.2.le⟩ hb'.1
  have hρx := hρ.sub hρ.mL ⟨hx.1.le, hx.2.le⟩ hx.1
  rw [S.cov.left] at hcov
  rw [hρ.left] at hρx
  have hT := (hρx.comp hcov).congr (G := coverOut Complex.I) fun r _ => by
    show coverOut Complex.I ((Fusion.side d).toRight ((Fusion.side d).toRight _)) = _
    rw [right_right]
  refine ⟨x, hx, hT.runR, trk_part hT hφ'.cont, fun hn => ?_⟩
  have hrun : (rootedArm d e).run (ρ x) = (Fusion.side d).toRight ((joined (low d) s).run x) := hρ.run x ⟨hx.1.le, hx.2.le⟩
  have hfr : (rootedArm d e).run (ρ x) ∈ frontier half := by
    rw [N17_2Far.isOpen_half.frontier_eq]
    refine ⟨(N65_3Fin.root_arm h.base.rooted e).2.2.2 ⟨ρ x, hρ.mem ⟨hx.1.le, hx.2.le⟩, rfl⟩, fun hh => hn ?_⟩
    have h2 := S.cov.run (ρ x) ⟨hb'.1.le, hb'.2.le⟩
    rw [h2]
    exact N57_2Fin.out_half N65_2Fin.I_mem ((N63_6Fin.toRight_half _ _).2 hh)
  have h3 := ((h.base.glue.1.2.2.2.2.2.2.2.1 e).2 (ρ x) ⟨⟨⟨hb'.1, hb'.2.trans_le hb.2⟩, hfr⟩, hb'.2⟩).1
  rw [← hrun]
  exact h3

/-- **The end of the proof** (deterministic): the contact rule carries the ray through the contact with the bank. -/
theorem go_touch {E : Set (Word × (Stage × HField))} {m i : ℕ} {t y : ℝ} {w : Word} {X : Stage} {G : HField} {f : ℂ → ℂ} {θ : ℂ → ℝ} {v r ε q' : ℝ}
    {κ' ρ : ℝ → ℝ} {R : Receiver} {z₀ : ℂ} {γ : Ray} (S : Split d s p q χ κ ψ) (ht : t ∈ Ioo 0 q)
    (A : StageAt E (dual d.K) (turnAngle s (Fusion.side d).opp m) (centeredOut (dual d.K) (lowField d)) (parentArm (low d) s) (Fusion.side d).opp t y w X G f θ v r ε κ')
    (P : Ported d s i w X G f v R q' ρ) (hXc : X.path.trace ⊆ closure half) (hγ : N28_2Fin.Fine (around hWin z₀) γ)
    (hold : ∀ R q x₀ t s' ρ σ, Faced (dual d.K) s.θ (originalField d) w X G (lray d (Fusion.side d) i) (Passage.ray hWin z₀ γ (dual d.K) s.θ) R q x₀ t s' ρ σ →
      ∃ r ∈ Ioo t 1, ∃ τ, τ t = σ t ∧ Carried R X.path (Passage.ray hWin z₀ γ (dual d.K) s.θ) t r τ)
    {τ : ℝ} (hτ : τ ∈ N25_6Fin.Alive (around hWin z₀) γ)
    (hco : Co (neg fun x => value ((parentArm d s).run x)) (neg (N43_1Fin.pos hWin z₀ γ)) (-(χ t)) (-τ)) :
    Co (fun x => value ((parentArm d s).run x)) (N43_1Fin.pos hWin z₀ γ) (χ t) τ := by
  set b := Passage.ray hWin z₀ γ (dual d.K) s.θ with hb
  set α : ℝ → ℂ := fun x => value (R.F (X.path.run x)) with hα
  have hpos : ∀ x ∈ N25_6Fin.Alive (around hWin z₀) γ, b.pos x = N43_1Fin.pos hWin z₀ γ x := fun x hx => N43_1Fin.ray_pos_eq hγ hx
  -- the bank near the contact is the image of the stage
  have g1 : Germ (fun x => value (outChart d ((parentArm (low d) s).run x))) α t r :=
    ⟨ε, A.pos, κ', A.mid, A.cont, A.mono, fun x hx => by
      obtain ⟨z, hz, e1, e2⟩ := A.clk x hx
      show value (R.F (X.path.run (κ' x))) = value (outChart d ((parentArm (low d) s).run x))
      rw [e1, e2, P.map]⟩
  have g2 : Germ (fun x => value ((parentArm d s).run x)) α (χ t) r := (germ_symm (trk_germ S.new ht)).trans g1
  -- near the time `r` the stage is in the receiver
  obtain ⟨r₀, hr₀, hnear⟩ := P.near
  obtain ⟨e, he, hrim⟩ : ∃ e > 0, ∀ x ∈ Icc (r - e) (r + e), x ∈ Icc (0 : ℝ) 1 → X.path.run x ∈ R.rim := by
    have h1 : ContinuousAt (fun x => value (X.path.run x)) r := by
      have h2 := N1_1.continuousAt_value (v : ℂ)
      rw [show pt (v : ℂ) = X.path.run r from A.run.symm] at h2
      exact ContinuousAt.comp (g := value) (f := X.path.run) h2 (run_cts X.path).continuousAt
    have h3 : ∀ᶠ x in 𝓝 r, X.path.run x ≠ pole := (run_cts X.path).continuousAt.eventually_ne (by rw [A.run]; exact OnePoint.coe_ne_infty _)
    obtain ⟨e, he, h4⟩ := Metric.eventually_nhds_iff.1 (h3.and (h1.eventually (ball_mem_nhds _ hr₀)))
    refine ⟨e / 2, by linarith, fun x hx hxI => ?_⟩
    obtain ⟨h5, h6⟩ := h4 (y := x) (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have h7 : X.path.run x = pt (value (X.path.run x)) := (N17_2Chart.pt_value h5).symm
    have h8 : value (X.path.run x) ∈ Hbar := by
      have := hXc ⟨x, hxI, rfl⟩
      rw [h7] at this
      exact N1_1.mem_closure_half this
    rw [h7]
    refine hnear _ h8 ?_
    have h9 : dist (value (X.path.run x)) (value (X.path.run r)) < r₀ := h6
    rw [A.run, dist_eq_norm] at h9
    exact h9
  -- the incoming arc
  obtain ⟨u, hu, σ, hσ, F⟩ := g2.co_neg.symm.trans hco
  set s₀ := max (max (-u) (r - e)) 0 with hs₀
  have hs0 : s₀ < r := max_lt (max_lt (by linarith) (by linarith)) A.time.1
  have hm : ∀ x ∈ Icc s₀ r, -x ∈ Icc (-r) u := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1, (le_max_left (-u) (r - e)).trans (le_max_left _ (0 : ℝ))]⟩
  have hinc : Carried R X.path b s₀ r fun x => -σ (-x) := by
    refine ⟨(F.cont.comp continuousOn_id.neg hm).neg, fun x hx x' hx' h => neg_lt_neg (F.mono (hm x' hx') (hm x hx) (by linarith)), fun x hx => ?_⟩
    have h1 : X.path.run x ∈ R.rim := hrim x ⟨((le_max_right (-u) (r - e)).trans (le_max_left _ (0 : ℝ))).trans hx.1, by linarith [hx.2]⟩
      ⟨(le_max_right _ _).trans hx.1, hx.2.trans A.time.2.le⟩
    have h2 : -σ (-x) ∈ N25_6Fin.Alive (around hWin z₀) γ := by
      have h3 := F.mono.monotoneOn (left_mem_Icc.2 hu.le) (hm x hx) (hm x hx).1
      rw [hσ] at h3
      obtain ⟨n, hn⟩ := hτ
      exact ⟨n, le_trans (by linarith) hn⟩
    refine ⟨h1, h2, ?_⟩
    have h3 : N43_1Fin.pos hWin z₀ γ (-σ (-x)) = value (R.F (X.path.run (- -x))) := F.pos (-x) (hm x hx)
    rw [neg_neg] at h3
    rw [hpos _ h2, h3]
    exact N62_8Fin.F_eq P.trans.1 h1
  -- the contact rule
  obtain ⟨r₁, hr₁, σ', hσ', hout⟩ := hold R q' v r s₀ ρ _
    ⟨P.pos, P.low, P.read, P.cont, P.inj, P.diff, P.lift, P.trans, P.mid, P.wcont, P.wmono, P.wall, A.time, A.run, ⟨le_max_right _ _, hs0⟩, hinc⟩
  refine g2.co.trans ⟨r₁, hr₁.1, σ', ?_, hout.cont, hout.mono, fun x hx => ?_⟩
  · rw [hσ']; show -σ (-r) = τ; rw [hσ, neg_neg]
  · obtain ⟨-, h2, h3⟩ := hout.mem x hx
    show N43_1Fin.pos hWin z₀ γ (σ' x) = value (R.F (X.path.run x))
    rw [h3, ← hpos _ h2]; rfl

/-- **`MeetStep`**, from the contacts of the next level. -/
theorem meetStep_of (hi : N66_3Fin.Inp) (h651 : N65_1Fin.Strong) (hC : ContactStep) : MeetStep := by
  intro K w u hK hw hu z hz
  have hk := N47_2Fin.dual_flowing hK.1
  have hb := N47_2Fin.outerSteps_valid K w
  obtain ⟨E, hE, hEf, hEr, hH⟩ := hold_good hk
  obtain ⟨S₀, hS₀, -⟩ := N62_8Fin.rigidStep hk
  obtain ⟨n, hn, hn'⟩ := N65_3Fin.exists_list
  let Z : (ℕ ⊕ ℕ) × Side → ℂ := fun i => Sum.elim (fun j => planeList (n j)) z i.1
  obtain ⟨-, h1, h2, h3, -⟩ := N43_4Fin.same_field (θ := 0) hk hb hn
  have hSF : SameField (.proper hWin (w.outerSteps K).mean) (dual K) (w.outerSteps K).law Z (fun i => i.2.θ) id
      fun h i => halfRay (dual K) i.2.θ (w.outerSteps K) (Z i) h := ⟨hk, h1, h2, h3, fun i => by
    rcases i with ⟨j | j, e⟩
    · exact (N43_4Fin.same_field (θ := e.θ) hk hb hn).2.2.2.2 j
    · exact (N43_4Fin.same_field (θ := e.θ) hk hb hz).2.2.2.2 j⟩
  have h4 := hH _ _ _ _ _ _ hSF
  rw [← N56_9Fin.out_law] at h4
  have hlow := lowStep hi.h35 K w u hK hw hu (fun s' g => _ ∧ _) fun s' => (hC K hK E hE hEf s').and
    (lapRule'_of hi h651 K hK S₀ hS₀ (s'.rootWord K) (N49_2Fin.word_ok hK).1 Complex.I N65_2Fin.I_mem)
  filter_upwards [ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable h4, hlow, two_ae hi (lowStep hi.h35) hK hw hu, wall_ae hi hK hw hu,
    N51_1Fin.Krn.tgt_ae hi.h35 hK hw hu, rayStep K w hK hw z hz] with g a1 ⟨a2, a3⟩ a4 a5 a6 a7
  intro d s p q χ κ ψ hS t ht hno hin i τ hτ he hco
  obtain ⟨x, hx, e1, e2, e3⟩ := hS.time a4 ht
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le hS.new.hv.2⟩
  have hnp : (parentArm (low d) s).run t ≠ pole := e1 ▸ (a3 s x hx).1
  have hcl := (endStep (low d) a4.next.pos a4.next.glue a4.next.rooted s).2.2 ⟨t, Ioo_subset_Icc_self ht1, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, (parentArm (low d) s).run t = realPt y := by
    have hf : (parentArm (low d) s).run t ∈ frontier half := by rw [N17_2Far.isOpen_half.frontier_eq]; exact ⟨hcl, hno⟩
    rcases N17_2Far.frontier_half_cases hf with h | ⟨y, h⟩
    exacts [absurd h hnp, ⟨y, h⟩]
  have hin' : outChart d (realPt y) ∈ half := by
    rw [← hy, ← hS.new.run t (Ioo_subset_Icc_self ht)]; exact hin
  obtain ⟨m, w', X, G, f, θ, v, r, ε, κ', A⟩ := a2 s x hx (e3 hno) t ht1 e2 y hy
  obtain ⟨j, hj, hW⟩ := a5 y hin'
  obtain ⟨hr, hXc⟩ := hEr _ A.self
  obtain ⟨R, q', ρ, P⟩ := exists_rcv (d := d) a6.ck A hr.1 hW hin'
  refine go_touch hS ht A P hXc (a7.good i s).1.1 ?_ hτ hco
  have h5 := a1 (Sum.inl j, Fusion.side d) (Sum.inr i, s) w' X G A.self
  simp only [Z, Sum.elim_inl, Sum.elim_inr, hn' j hj] at h5
  exact h5

/-- **`RideStep`**: what is left is `ContactStep`, besides the inputs. -/
theorem rideStep_of_contact (hi : N66_3Fin.Inp) (h651 : N65_1Fin.Strong) (h653 : N65_3Fin.Statement) (hC : ContactStep) : RideStep :=
  rideStep_of_meet hi h653 (meetStep_of hi h651 hC)

end IGBlueprint.Lib.N65_4Fin
