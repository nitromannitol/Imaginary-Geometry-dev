import IGBlueprint.Lib.N65_3FinRpr

/-!
# Node 65.3, `PortStep`: the contact rule at the joint

`port_go`: at a flow stage (`StageAt`) whose image under the chart `F` is a piece of the curve `Z`, the contact rule carries a ray through the contact with `Z`
(the proof is the one of `N65_4Fin.go_touch`). `portStep`: this at the joint, with the chart `Fo c` of the cut, the receiver `port_rcv` and the wall of `WallFor`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N28_2Fin (Co neg)
open IGBlueprint.Lib.N62_8Fin (Carried)
open IGBlueprint.Lib.N63_7Fin (Fo ta)
open IGBlueprint.Lib.N65_4Fin (StageAt HasStage Faced KeepsAt turnAngle germ_symm trk_germ run_cts)
open IGBlueprint.Fusion (parentArm)
open QuantumZipper (Hbar)

/-- **The contact rule carries a ray through the contact.** -/
theorem port_go {F : SphereMap} {E : Set (Word × (Stage × HField))} {σ₀ : Side} {k φ φ' : ℝ} {g₀ g : HField} {Y Z : Curve} {P' : Passage}
    {t y T : ℝ} {w : Word} {X : Stage} {G : HField} {f : ℂ → ℂ} {θ : ℂ → ℝ} {v r ε q' : ℝ} {κ' ρ : ℝ → ℝ} {R : Receiver} {z₀ : ℂ} {γ : Ray}
    (hYZ : Germ (fun x => value (F (Y.run x))) (fun x => value (Z.run x)) t T)
    (A : StageAt E k φ' g₀ Y σ₀ t y w X G f θ v r ε κ') (P : PortAt F k φ g P' w X G f v R q' ρ) (hXc : X.path.trace ⊆ closure half)
    (hγ : N28_2Fin.Fine (around hWin z₀) γ)
    (hold : ∀ R q x₀ t s' ρ σ, Faced k φ g w X G P' (Passage.ray hWin z₀ γ k φ) R q x₀ t s' ρ σ →
      ∃ r ∈ Ioo t 1, ∃ τ, τ t = σ t ∧ Carried R X.path (Passage.ray hWin z₀ γ k φ) t r τ)
    {τ : ℝ} (hτ : τ ∈ N25_6Fin.Alive (around hWin z₀) γ)
    (hco : Co (neg fun x => value (Z.run x)) (neg (N43_1Fin.pos hWin z₀ γ)) (-T) (-τ)) :
    Co (fun x => value (Z.run x)) (N43_1Fin.pos hWin z₀ γ) T τ := by
  set b := Passage.ray hWin z₀ γ k φ with hb
  set α : ℝ → ℂ := fun x => value (R.F (X.path.run x)) with hα
  have hpos : ∀ x ∈ N25_6Fin.Alive (around hWin z₀) γ, b.pos x = N43_1Fin.pos hWin z₀ γ x := fun x hx => N43_1Fin.ray_pos_eq hγ hx
  -- the bank near the contact is the image of the stage
  have g1 : Germ (fun x => value (F (Y.run x))) α t r :=
    ⟨ε, A.pos, κ', A.mid, A.cont, A.mono, fun x hx => by
      obtain ⟨z, hz, e1, e2⟩ := A.clk x hx
      show value (R.F (X.path.run (κ' x))) = value (F (Y.run x))
      rw [e1, e2, P.map]⟩
  have g2 : Germ (fun x => value (Z.run x)) α T r := (germ_symm hYZ).trans g1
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
  obtain ⟨u, hu, σ, hσ, FF⟩ := g2.co_neg.symm.trans hco
  set s₀ := max (max (-u) (r - e)) 0 with hs₀
  have hs0 : s₀ < r := max_lt (max_lt (by linarith) (by linarith)) A.time.1
  have hm : ∀ x ∈ Icc s₀ r, -x ∈ Icc (-r) u := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1, (le_max_left (-u) (r - e)).trans (le_max_left _ (0 : ℝ))]⟩
  have hinc : Carried R X.path b s₀ r fun x => -σ (-x) := by
    refine ⟨(FF.cont.comp continuousOn_id.neg hm).neg, fun x hx x' hx' h => neg_lt_neg (FF.mono (hm x' hx') (hm x hx) (by linarith)), fun x hx => ?_⟩
    have h1 : X.path.run x ∈ R.rim := hrim x ⟨((le_max_right (-u) (r - e)).trans (le_max_left _ (0 : ℝ))).trans hx.1, by linarith [hx.2]⟩
      ⟨(le_max_right _ _).trans hx.1, hx.2.trans A.time.2.le⟩
    have h2 : -σ (-x) ∈ N25_6Fin.Alive (around hWin z₀) γ := by
      have h3 := FF.mono.monotoneOn (left_mem_Icc.2 hu.le) (hm x hx) (hm x hx).1
      rw [hσ] at h3
      obtain ⟨n, hn⟩ := hτ
      exact ⟨n, le_trans (by linarith) hn⟩
    refine ⟨h1, h2, ?_⟩
    have h3 : N43_1Fin.pos hWin z₀ γ (-σ (-x)) = value (R.F (X.path.run (- -x))) := FF.pos (-x) (hm x hx)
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

/-- **`PortStep`**: the contact rule at the joint. -/
theorem portStep : PortStep := by
  intro d d' t c O E z p x y i _ _ hC hE hH hfine _ hT hS hi hW hin
  obtain ⟨m, w, X, G, f, θ, v, r, ε, κ, A⟩ := hS
  obtain ⟨a, b, a', b', ζ, hζ, hx, rfl⟩ := hT.clk
  obtain ⟨δ, hδ, β, hl, b1, b2, b3⟩ := hW
  have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hζ.hu.1.trans_lt hx.1, hx.2.trans_le hζ.hv.2⟩
  have hin' : Fo c (realPt y) ∈ half := by
    rw [← hT.real, ← hζ.run x (Ioo_subset_Icc_self hx)]; exact hin
  have hyO : (y : ℂ) ∈ O := by
    obtain ⟨z₁, h1, h2⟩ := hC.mem (opc d) x hx1
    rw [hT.real] at h2
    have h3 : (y : ℂ) = z₁ := N62_8Fin.pt_inj h2
    exact h3 ▸ h1
  obtain ⟨hr, hXc⟩ := hE _ A.self
  obtain ⟨R, q, ρ, P⟩ := port_rcv (pchart_Fo hC.cu) A hr.1 hC.opn hyO hC.fld hδ hl b1 b2 b3 hin'
  intro j τ hτ _ hco
  exact port_go (trk_germ hζ hx) A P hXc (hfine j) (hH i j (opc d) hi w X G A.self) hτ hco

end IGBlueprint.Lib.N65_3Fin
