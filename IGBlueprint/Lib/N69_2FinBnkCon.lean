import IGBlueprint.Lib.N69_2FinBnkStg
import IGBlueprint.Lib.N69_2FinBnkWal
import IGBlueprint.Lib.N69_2FinBnkFar
import IGBlueprint.Lib.N65_3FinRpg

/-!
# Node 69.2, `BankStep`: the contacts of the walks with the slit

`port_fun`: the contact rule at a flow stage, for a function which runs along the image of the walk. `far_keeps`: at a time at which the walk of a copy is at a real point
which goes to the far bank of the slit, its outward image keeps the common arcs with the rays of the list.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N28_2Fin (Co neg)
open IGBlueprint.Lib.N62_8Fin (Carried)
open IGBlueprint.Lib.N65_4Fin (StageAt Faced germ_symm run_cts)
open IGBlueprint.Lib.N65_3Fin (PortAt Pchart port_rcv)
open IGBlueprint.Lib.N61_3Fin (Ag)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N69_3Fin (toO toO_cont toO_maps)
open QuantumZipper (Hbar)

/-- **The contact rule carries a ray through the contact** (`N65_3Fin.port_go` for a function). -/
theorem port_fun {F : SphereMap} {E : Set (Word × (Stage × HField))} {σ₀ : Side} {k φ φ' : ℝ} {g₀ g : HField} {Y : Curve} {ζ : ℝ → ℂ} {P' : Passage}
    {t y T : ℝ} {w : Word} {X : Stage} {G : HField} {f : ℂ → ℂ} {θ : ℂ → ℝ} {v r ε q' : ℝ} {κ' ρ : ℝ → ℝ} {R : Receiver} {z₀ : ℂ} {γ : Ray}
    (hYZ : Germ (fun x => value (F (Y.run x))) ζ t T)
    (A : StageAt E k φ' g₀ Y σ₀ t y w X G f θ v r ε κ') (P : PortAt F k φ g P' w X G f v R q' ρ) (hXc : X.path.trace ⊆ closure half)
    (hγ : N28_2Fin.Fine (around hWin z₀) γ)
    (hold : ∀ R q x₀ t s' ρ σ, Faced k φ g w X G P' (Passage.ray hWin z₀ γ k φ) R q x₀ t s' ρ σ →
      ∃ r ∈ Ioo t 1, ∃ τ, τ t = σ t ∧ Carried R X.path (Passage.ray hWin z₀ γ k φ) t r τ)
    {τ : ℝ} (hτ : τ ∈ N25_6Fin.Alive (around hWin z₀) γ)
    (hco : Co (neg ζ) (neg (N43_1Fin.pos hWin z₀ γ)) (-T) (-τ)) :
    Co ζ (N43_1Fin.pos hWin z₀ γ) T τ := by
  set b := Passage.ray hWin z₀ γ k φ with hb
  set α : ℝ → ℂ := fun x => value (R.F (X.path.run x)) with hα
  have hpos : ∀ x ∈ N25_6Fin.Alive (around hWin z₀) γ, b.pos x = N43_1Fin.pos hWin z₀ γ x := fun x hx => N43_1Fin.ray_pos_eq hγ hx
  -- the bank near the contact is the image of the stage
  have g1 : Germ (fun x => value (F (Y.run x))) α t r :=
    ⟨ε, A.pos, κ', A.mid, A.cont, A.mono, fun x hx => by
      obtain ⟨z, hz, e1, e2⟩ := A.clk x hx
      show value (R.F (X.path.run (κ' x))) = value (F (Y.run x))
      rw [e1, e2, P.map]⟩
  have g2 : Germ ζ α T r := (germ_symm hYZ).trans g1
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

variable {a : Arrival} {i : ℕ}

/-- The outward chart of a copy carries the field. -/
theorem toO_chart (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hg : gapV a i ≠ 0) :
    Pchart (toO a i) fun z => a.stem.hydroArg (localCoord (Rm a i) z) + alp a i z := by
  have cF := toO_conf (i := i) hz hg
  have hL := slit_arg (i := i) hz hg
  have eF : EqOn (localCoord (toO a i)) (N59_2Fin.hf a.stem ∘ localCoord (Rm a i)) H := fun z hz' => (toO_pt hz hg hz').2
  have hd : DifferentiableOn ℂ (localCoord (toO a i)) H := cF.hol.congr eF
  have hj : InjOn (localCoord (toO a i)) H := cF.inj.congr eF.symm
  have him : toO a i '' half = pt '' (localCoord (toO a i) '' H) := by
    show toO a i '' (pt '' H) = _
    rw [image_image, image_image]
    exact image_congr fun z hz' => (toO_pt hz hg hz').1.trans (congrArg pt (toO_pt hz hg hz').2.symm)
  have hc := (toO_cont hz hg).mono subset_closure
  have hcon : IsConnected half := by
    refine IsConnected.image ?_ _ OnePoint.continuous_coe.continuousOn
    exact ⟨⟨Complex.I, by show (0:ℝ) < Complex.I.im; simp⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩
  refine ⟨toO_cont hz hg, ⟨⟨N17_2Far.isOpen_half, hcon⟩, ⟨?_, hcon.image _ hc⟩, (toO_inj hz hg).bijOn_image, hc, fun z hz' _ => ?_⟩, (toO_half hz hg).image_subset,
    N43_4Fin.lift_congr hL eF⟩
  · rw [him]
    exact OnePoint.isOpenMap_coe _ (SmallGammaGeodesics.CC.isOpen_image_conf N1_2.isOpen_H hd hj)
  · obtain ⟨p, hp, e⟩ := hz'
    rw [← OnePoint.coe_injective e]
    exact hd.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hp)

/-- The contact rule at the stem, for the samples in `E` and the rays of the list `z`. -/
def StemHold (E : Set (Word × (Stage × HField))) (K : ℝ) (w : Word) (z : ℕ → ℂ) (v : ℂ) (g : HField) : Prop :=
  ∀ (j : ℕ) (s : Side), ∀ w' X G, (w', (X, G)) ∈ E →
    let a := Passage.ray hWin v (halfRay (dual K) Side.right.θ (w.outerSteps K) v (centeredOut (dual K) g)) (dual K) Side.right.θ
    let b := Passage.ray hWin (z j) (halfRay (dual K) s.θ (w.outerSteps K) (z j) (centeredOut (dual K) g)) (dual K) s.θ
    ∀ R q x₀ t s' ρ σ, Faced (dual K) s.θ (centeredOut (dual K) g) w' X G a b R q x₀ t s' ρ σ → ∃ r ∈ Ioo t 1, ∃ τ, τ t = σ t ∧ Carried R X.path b t r τ

/-- What is used of the samples in `E`. -/
def GoodE (E : Set (Word × (Stage × HField))) : Prop := ∀ e ∈ E, e.1.ready ∧ e.2.1.path.trace ⊆ closure half ∧ InjOn e.2.1.path.run (Ico 0 1) ∧
  ∀ s t : ℝ, 0 ≤ s → s < t → t < 1 → ∃ r ∈ Ioo s t, e.2.1.path.run r ∈ half

section Far

variable {K : ℝ} {w : Word} {g : HField} {E : Set (Word × (Stage × HField))} {z : ℕ → ℂ} {σ s : Side} {t y : ℝ}

/-- **The receiver at a contact with the far bank.** -/
theorem far_port (hE : GoodE E) (hk : a.k = dual K) (hθ : a.θ = Side.right.θ) (hb : a.b = w.outerSteps K)
    (hh : a.h = centeredOut (dual K) g) (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hw : N62_2Fin.Wlk a.z a.ray a.stem (realPt a.x))
    (hi : i ≤ a.index.natAbs) (hf : FarAt a i y) (hy : y ∈ σ.ray) (hs : Stage0 E (dual K) s σ (ofV a i) (wlkV K a i s) t y) :
    ∃ w' X G f θ v r ε κ R q ρ, StageAt E (dual K) s.θ (ofV a i) (wlkV K a i s) σ t y w' X G f θ v r ε κ ∧
      PortAt (toO a i) (dual K) s.θ (centeredOut (dual K) g) (Passage.ray hWin a.z (halfRay (dual K) Side.right.θ (w.outerSteps K) a.z (centeredOut (dual K) g))
        (dual K) Side.right.θ) w' X G f v R q ρ := by
  have hg := gap_ne (i := i) hz.mid
  obtain ⟨σ', h1, h2, -, -, δ, hδ, h3, h4, h5⟩ := far_loc hz hi hf
  obtain rfl : σ' = σ := N59_1Fin.side_unique h1 hy
  obtain ⟨b, b1, b2, b3⟩ := stem_clock hz hw σ'
  obtain ⟨w', X, G, f, θ, v, r, ε, κ, A⟩ := hs
  have hray : a.ray = halfRay (dual K) Side.right.θ (w.outerSteps K) a.z (centeredOut (dual K) g) := by unfold Arrival.ray; rw [hk, hθ, hb, hh]
  set P := Passage.ray hWin a.z (halfRay (dual K) Side.right.θ (w.outerSteps K) a.z (centeredOut (dual K) g)) (dual K) Side.right.θ with hP
  have hfin := hw.fine
  rw [hray] at hfin b3
  have hyI : y ∈ Ioo (y - δ) (y + δ) := ⟨by linarith, by linarith⟩
  have hval : ∀ x ∈ Ioo (y - δ) (y + δ), pt (P.pos (b (imR a i x))) = toO a i (realPt x) := fun x hx => by
    obtain ⟨c1, c2⟩ := b3 _ (h3 x hx).2
    rw [hP, N43_1Fin.ray_pos_eq hfin c1, c2]
    show _ = a.stem.hydroChart (Rm a i (realPt x))
    rw [Rm_real (h3 x hx).1]
  have hin : toO a i (realPt y) ∈ half := by
    rw [← hval y hyI, hP, N43_1Fin.ray_pos_eq hfin (b3 _ (h3 y hyI).2).1]
    exact ⟨_, (N43_2Fin.path_of_fine hfin).maps (b3 _ (h3 y hyI).2).1, rfl⟩
  have hfld : Ag univ (ofV a i) (coordField hWin (localCoord (toO a i)) (fun z => a.stem.hydroArg (localCoord (Rm a i) z) + alp a i z) (chi (dual K)) (centeredOut (dual K) g)) := by
    have e : ofV a i = coordField hWin (localCoord (toO a i)) (fun z => a.stem.hydroArg (localCoord (Rm a i) z) + alp a i z) (chi (dual K)) (centeredOut (dual K) g) := by
      refine Eq.trans (out_plain (i := i) hz hg) ?_
      rw [hh, hk]
      exact N42_1Fin.pullAdd_congr (fun z hz' => (toO_pt hz hg hz').2.symm) (fun z _ => rfl) _
    intro ψ _; rw [e]
  obtain ⟨hr, -⟩ := hE _ A.self
  have A' : StageAt E (dual K) (N65_4Fin.turnAngle s σ' 0) (ofV a i) (wlkV K a i s) σ' t y w' X G f θ v r ε κ := by
    unfold N65_4Fin.turnAngle; simpa using A
  obtain ⟨R, q, ρ, Q⟩ := port_rcv (toO_chart hz hg) A' hr.1 isOpen_univ (mem_univ _) hfld hδ
    (b := fun x => b (imR a i x)) ((hfin.isPath (p := .flow (dual K) 0 0) (θ := Side.right.θ) (j := 0)).arc _ (b3 _ (h3 y hyI).2).1)
    (b1.comp h4 fun x hx => (h3 x hx).2) (fun x hx x' hx' hlt => b2 (h3 x hx).2 (h3 x' hx').2 (h5 hx hx' hlt)) hval hin
  exact ⟨w', X, G, f, θ, v, r, ε, κ, R, q, ρ, A, Q⟩

/-- **A contact with the far bank.** -/
theorem far_keeps (hE : GoodE E) (hk : a.k = dual K) (hθ : a.θ = Side.right.θ) (hb : a.b = w.outerSteps K)
    (hh : a.h = centeredOut (dual K) g) (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hw : N62_2Fin.Wlk a.z a.ray a.stem (realPt a.x))
    (hi : i ≤ a.index.natAbs) (hf : FarAt a i y) (hy : y ∈ σ.ray) (hs : Stage0 E (dual K) s σ (ofV a i) (wlkV K a i s) t y)
    (hH : StemHold E K w z a.z g) (hfine : ∀ j, N28_2Fin.Fine (around hWin (z j)) (halfRay (dual K) s.θ (w.outerSteps K) (z j) (centeredOut (dual K) g)))
    (j : ℕ) {τ : ℝ} (hτ : τ ∈ Lv (dual K) s.θ (w.outerSteps K) (z j) (centeredOut (dual K) g))
    (hco : Co (neg fun x => value (toO a i ((wlkV K a i s).run x))) (neg (Xr (dual K) s.θ (w.outerSteps K) (z j) (centeredOut (dual K) g))) (-t) (-τ)) :
    Co (fun x => value (toO a i ((wlkV K a i s).run x))) (Xr (dual K) s.θ (w.outerSteps K) (z j) (centeredOut (dual K) g)) t τ := by
  obtain ⟨w', X, G, f, θ, v, r, ε, κ, R, q, ρ, A, Q⟩ := far_port hE hk hθ hb hh hz hw hi hf hy hs
  exact port_fun ⟨1, one_pos, id, rfl, continuousOn_id, strictMonoOn_id, fun _ _ => rfl⟩ A Q (hE _ A.self).2.1 (hfine j) (hH j s w' X G A.self) hτ hco

/-- **At a contact the image of the walk is a local arc.** -/
theorem far_arc (hE : GoodE E) (hk : a.k = dual K) (hθ : a.θ = Side.right.θ) (hb : a.b = w.outerSteps K)
    (hh : a.h = centeredOut (dual K) g) (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hw : N62_2Fin.Wlk a.z a.ray a.stem (realPt a.x))
    (hi : i ≤ a.index.natAbs) (hf : FarAt a i y) (hy : y ∈ σ.ray) (hs : Stage0 E (dual K) s σ (ofV a i) (wlkV K a i s) t y)
    (hin : ∀ᶠ x in 𝓝 t, toO a i ((wlkV K a i s).run x) ∈ half) :
    ∃ O ∈ 𝓝 t, InjOn (fun x => value (toO a i ((wlkV K a i s).run x))) O := by
  obtain ⟨w', X, G, f, θ, v, r, ε, κ, R, q, ρ, A, Q⟩ := far_port hE hk hθ hb hh hz hw hi hf hy hs
  obtain ⟨-, hXc, hXi, -⟩ := hE _ A.self
  obtain ⟨r₀, hr₀, hnear⟩ := Q.near
  have hκ : ContinuousAt κ t := A.cont.continuousAt (Icc_mem_nhds (by linarith [A.pos]) (by linarith [A.pos]))
  have h1 : ContinuousAt (fun x => value (X.path.run (κ x))) t := by
    have h2 := N1_1.continuousAt_value (v : ℂ)
    have h3 : ContinuousAt value (X.path.run (κ t)) := by rw [A.mid, A.run]; exact h2
    exact ContinuousAt.comp (f := fun x => X.path.run (κ x)) h3 (((run_cts X.path).continuousAt).comp hκ)
  have hv : value (X.path.run (κ t)) = v := by rw [A.mid, A.run]; rfl
  have h4 := h1.eventually (ball_mem_nhds _ hr₀)
  have h5 : ∀ᶠ x in 𝓝 t, κ x ∈ Ico (0 : ℝ) 1 := (hκ.eventually (Ioo_mem_nhds (by rw [A.mid]; exact A.time.1) (by rw [A.mid]; exact A.time.2))).mono fun _ h => ⟨h.1.le, h.2⟩
  have h6 : ∀ᶠ x in 𝓝 t, x ∈ Icc (t - ε) (t + ε) := Icc_mem_nhds (by linarith [A.pos]) (by linarith [A.pos])
  refine ⟨_, (h4.and h5).and (h6.and hin), ?_⟩
  rintro x ⟨⟨a1, a2⟩, a3, a4⟩ x' ⟨⟨b1, b2⟩, b3, b4⟩ e
  have hrim : ∀ {x}, dist (value (X.path.run (κ x))) (value (X.path.run (κ t))) < r₀ → x ∈ Icc (t - ε) (t + ε) →
      X.path.run (κ x) ∈ R.rim ∧ R.F (X.path.run (κ x)) = toO a i ((wlkV K a i s).run x) := fun {x} c1 c2 => by
    obtain ⟨z, hz, e1, e2⟩ := A.clk x c2
    rw [e1, hv, dist_eq_norm] at c1
    exact ⟨by rw [e1]; exact hnear z hz c1, by rw [e1, e2]; exact Q.map z⟩
  obtain ⟨c1, c2⟩ := hrim a1 a3
  obtain ⟨d1, d2⟩ := hrim b1 b3
  have e3 : toO a i ((wlkV K a i s).run x) = toO a i ((wlkV K a i s).run x') := by
    rw [← N67_1Fin.pt_val a4, ← N67_1Fin.pt_val b4]; exact congrArg pt e
  have e4 := Q.inj c1 d1 (by rw [c2, d2, e3])
  exact A.mono.injOn a3 b3 (hXi a2 b2 e4)

/-- **Before a contact the walk is in the half-plane** at times arbitrarily close. -/
theorem stage_up (hE : GoodE E) (hs : Stage0 E (dual K) s σ (ofV a i) (wlkV K a i s) t y) {c : ℝ} (hc : c < t) :
    ∃ x ∈ Ioo c t, (wlkV K a i s).run x ∈ half := by
  obtain ⟨w', X, G, f, θ, v, r, ε, κ, A⟩ := hs
  obtain ⟨-, -, -, hl⟩ := hE _ A.self
  have hp := A.pos
  set c' := max c (t - ε) with hc'
  have h1 : c' < t := max_lt hc (by linarith)
  have h2 : Icc c' t ⊆ Icc (t - ε) (t + ε) := fun x hx => ⟨(le_max_right _ _).trans hx.1, by linarith [hx.2]⟩
  have h3 := A.mono (h2 ⟨le_rfl, h1.le⟩) (h2 ⟨h1.le, le_rfl⟩) h1
  rw [A.mid] at h3
  obtain ⟨r', hr', h4⟩ := hl _ _ (A.maps (h2 ⟨le_rfl, h1.le⟩)).1 h3 A.time.2
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc h1.le (A.cont.mono h2) (show r' ∈ Icc (κ c') (κ t) by rw [A.mid]; exact ⟨hr'.1.le, hr'.2.le⟩)
  have hx1 : x ≠ c' := fun e => by rw [e] at hr'; exact lt_irrefl _ hr'.1
  have hx2 : x ≠ t := fun e => by rw [e, A.mid] at hr'; exact lt_irrefl _ hr'.2
  refine ⟨x, ⟨(le_max_left _ _).trans_lt (lt_of_le_of_ne hx.1 hx1.symm), lt_of_le_of_ne hx.2 hx2⟩, ?_⟩
  obtain ⟨z, -, e1, e2⟩ := A.clk x (h2 hx)
  rw [e1] at h4
  obtain ⟨p, hp', e⟩ := h4
  obtain rfl : p = z := OnePoint.coe_injective e
  rw [e2]; exact ⟨_, A.plate.up hp', rfl⟩

end Far

end IGBlueprint.Lib.N69_2Fin
