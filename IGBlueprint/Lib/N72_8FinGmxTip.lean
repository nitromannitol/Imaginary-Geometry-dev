import IGBlueprint.Lib.N72_8FinGmxCnr
import IGBlueprint.Lib.N72_8FinGmxMap

/-!
# Node 72.8, `GoMixed`: the tip of the walk of the corner in the plane of the seen walk

`cnr_fld`: the map `ψ` of `Cnr` carries the field of the seen walk to that of the walk of the corner. `fol_of`: with the tip chart `fA` of the walk of the corner, `ψ ∘ fA` is a folded
picture (`Fol`) near `0`. `fol_fld`: the field in the tip chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N72_8Fin.Gmx

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (seen Tip upWin real_of real_mem H_sub ray_of)
open IGBlueprint.Lib.N59_2Fin (isOpen_uh)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N72_5Fin (WalkTests passageField)
open IGBlueprint.Lib.N72_7Fin
open QuantumZipper (Hbar)

variable {ψ : ℂ → ℂ} {α : ℂ → ℝ} {r y : ℝ} {T : Set ℂ}

/-- **The folded picture at the tip.** -/
theorem fol_of (Q : Cnr ψ α r T y) {T₁ : Set ℂ} {fA : ℂ → ℂ} {θA : ℂ → ℝ} (tA : Tip 0 .left T₁ (-1) fA θA) (hT : ∀ z ∈ T₁, z = 0 ∨ ∃ u ∈ Icc (-1 : ℝ) 0, z = u) :
    ∃ δ, Fol (ψ ∘ fA) (fun z => α (fA z) + θA z) δ T y ∧ ∀ z ∈ ball (0 : ℂ) δ, z ∈ Hbar → fA z ∈ ball (-1 : ℂ) r := by
  have c0 : (0 : ℂ) ∈ Hbar := by show (0 : ℝ) ≤ (0 : ℂ).im; simp
  have e0 : fA 0 = -1 := by rw [tA.tip]; push_cast; rfl
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhdsWithin_iff.1 ((tA.plate.cont 0 c0).eventually (by rw [e0]; exact ball_mem_nhds _ Q.pos))
  have hb : ∀ z ∈ ball (0 : ℂ) δ, z ∈ Hbar → fA z ∈ ball (-1 : ℂ) r := fun z hz hz' => h1 ⟨hz, hz'⟩
  have hm : MapsTo fA (ball (0 : ℂ) δ ∩ H) (ball (-1 : ℂ) r ∩ H) := fun z hz => ⟨hb z hz.1 (H_sub hz.2), tA.plate.up hz.2⟩
  have hd : DifferentiableOn ℂ fA (ball (0 : ℂ) δ ∩ H) := tA.plate.hol.mono inter_subset_right
  have neg : ∀ x : ℝ, x < 0 → fA x = ((fA x).re : ℂ) ∧ (fA x).re < -1 := fun x hx => by
    have hr : x ∈ Side.left.ray := by show 0 < Side.left.sign * x; simp only [Side.sign]; linarith
    refine ⟨real_of (tA.im_ray hr), ?_⟩
    have h2 := tA.pos_pos (s := -x) (by linarith)
    have h3 : 0 < Side.left.sign * ((fA ((Side.left.sign * -x : ℝ) : ℂ)).re - (-1)) := h2
    rw [show Side.left.sign * -x = x by simp [Side.sign]] at h3
    simp only [Side.sign] at h3; linarith
  refine ⟨δ, ⟨hδ, ⟨?_, Q.diff.comp hd hm, fun z hz w hw e => tA.plate.inj hz.2 hw.2 (Q.inj (hm hz) (hm hw) e), ?_⟩, fun z hz hz' => ?_, fun x hx hx0 => ?_, fun x hx hx0 => ?_, ?_,
    fun x hx hx0 => ?_⟩, hb⟩
  · exact Q.cont.comp (tA.plate.cont.mono inter_subset_right) fun z hz => ⟨hb z hz.1 hz.2, tA.plate.maps hz.2⟩
  · refine ⟨(Q.lift.1.comp hd.continuousOn hm).add (tA.plate.lift.1.mono inter_subset_right), fun z hz => ?_⟩
    have h1 : deriv (ψ ∘ fA) z = deriv ψ (fA z) * deriv fA z :=
      deriv_comp z (Q.diff.differentiableAt ((isOpen_ball.inter isOpen_uh).mem_nhds (hm hz))) (tA.plate.hol.differentiableAt (isOpen_uh.mem_nhds hz.2))
    rw [h1]
    exact N47_2FinLaw.argMul (Q.lift.2 _ (hm hz)) (tA.plate.lift.2 z hz.2)
  · exact Q.up _ (hb z hz (H_sub hz')) (tA.plate.up hz')
  · obtain ⟨e1, e2⟩ := neg x hx0
    have hbx := hb x hx (real_mem x)
    rw [e1] at hbx
    obtain ⟨n1, n2, n3, -, n5⟩ := Q.neg _ hbx e2
    show (ψ (fA x)).im = 0 ∧ ψ (fA x) ∉ T ∧ (ψ (fA x)).re < 0 ∧ _
    rw [e1]
    refine ⟨n1, n2, n3, ?_⟩
    have hr : x ∈ Side.left.ray := by show 0 < Side.left.sign * x; simp only [Side.sign]; linarith
    have h2 := tA.flat x hx0.ne (tA.free x hr)
    have h3 : Tendsto (fun z => α (fA z)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
      refine n5.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · rw [← e1]; exact N59_1Fin.tendsto_real tA.plate x
      · filter_upwards [self_mem_nhdsWithin] with z hz using tA.plate.up hz
    have := h3.add h2
    rwa [add_zero] at this
  · have hbx := hb x hx (real_mem x)
    have hn : ∀ z ∈ ball (-1 : ℂ) r, z.re < 0 := fun z hz => by
      rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at hz
      have h2 := (Complex.re_le_norm (z + 1)).trans_lt hz
      rw [Complex.add_re, Complex.one_re] at h2
      linarith [Q.one]
    have hin : fA x ∈ T₁ := by
      rcases hx0.eq_or_lt with h2 | h2
      · rw [← h2, Complex.ofReal_zero, tA.tip]; exact tA.mem
      · refine (tA.bd .right x (by show 0 < Side.right.sign * x; simpa [Side.sign] using h2)).resolve_right fun h3 => ?_
        have h4 := h3.2
        simp only [Side.sign] at h4
        linarith [hn _ hbx]
    rcases hT _ hin with h2 | ⟨u, hu, h2⟩
    · have := hn _ hbx; rw [h2] at this; simp at this
    · show ψ (fA x) ∈ T
      rw [h2] at hbx ⊢; exact Q.wall u hbx hu.1
  · show ψ (fA 0) = y; rw [e0]; exact Q.at_
  · obtain ⟨e1, e2⟩ := neg x hx0
    have hbx := hb x hx (real_mem x)
    rw [e1] at hbx
    show (ψ (fA x)).re < y
    rw [e1]; exact (Q.neg _ hbx e2).2.2.2.1

/-- **The field in the tip chart.** -/
theorem fol_fld (Q : Cnr ψ α r T y) {δ : ℝ} {k c : ℝ} {T₁ : Set ℂ} {fA : ℂ → ℂ} {θA : ℂ → ℝ} (tA : Tip 0 .left T₁ (-1) fA θA) {G₁ G₂ : HField}
    (hb : ∀ z ∈ ball (0 : ℂ) δ, z ∈ Hbar → fA z ∈ ball (-1 : ℂ) r) (hU : ∀ z ∈ ball (-1 : ℂ) r, z ∈ H → ψ z ∈ H)
    (hf : restrictField (win (H ∩ ball (-1 : ℂ) r)) G₁ = coordField (win (H ∩ ball (-1 : ℂ) r)) ψ α (chi k) G₂) :
    restrictField (upWin (isOpen_ball (x := (0 : ℂ)) (ε := δ))) (coordField hWin fA θA (chi k) (shift G₁ c)) =
      coordField (upWin isOpen_ball) (ψ ∘ fA) (fun z => α (fA z) + θA z) (chi k) (shift G₂ c) := by
  set V := upWin (isOpen_ball (x := (0 : ℂ)) (ε := δ)) with hV
  set W := win (H ∩ ball (-1 : ℂ) r) with hW
  have pW : points W = H ∩ ball (-1 : ℂ) r := N61_3Fin.pts isOpen_ball
  have hle : V ≤ hWin := fun z hz => hz.2
  have sV : points V ⊆ H := fun z (hz : z ∈ ball (0 : ℂ) δ ∩ H) => hz.2
  have hm : MapsTo fA (points V) (points W) := fun z (hz : z ∈ ball (0 : ℂ) δ ∩ H) => by
    rw [pW]; exact ⟨tA.plate.up hz.2, hb z hz.1 (H_sub hz.2)⟩
  have wh : W ≤ hWin := N61_3Fin.win_sub isOpen_ball
  have pr : points W ⊆ ball (-1 : ℂ) r ∩ H := by rw [pW, inter_comm]
  have lW : ContinuousOn α (points W) := Q.lift.1.mono pr
  have mW : MapsTo ψ (points W) (points hWin) := fun z hz => hU z (pr hz).1 (pr hz).2
  -- the shift
  have hs : restrictField W (shift G₁ c) = coordField W ψ α (chi k) (shift G₂ c) := by
    rw [N29_12Fin.restrict_shift wh, hf]
    exact (N40_3Fin.coord_shift (U := hWin) (Q.diff.mono pr) (Q.inj.mono pr) mW lW (chi k) G₂ c).symm
  have c1 : ContinuousOn (fun z => -chi k * θA z) (points V) := continuousOn_const.mul (tA.plate.lift.1.mono sV)
  have e1 : restrictField V (coordField hWin fA θA (chi k) (shift G₁ c)) = pullAdd V fA (fun z => -chi k * θA z) (shift G₁ c) :=
    N21_2.restrictField_pullAdd (U := hWin) hle tA.plate.hol tA.plate.inj tA.plate.up (continuousOn_const.mul tA.plate.lift.1) _
  have e2 : pullAdd V fA (fun z => -chi k * θA z) (shift G₁ c) = coordField V fA θA (chi k) (coordField W ψ α (chi k) (shift G₂ c)) := by
    rw [← hs]
    exact (N25_6Fin.pullAdd_restr (tA.plate.hol.mono sV) (tA.plate.inj.mono sV) hm wh c1 _).symm
  rw [e1, e2]
  exact N14_1.coordField_comp_on (U := hWin) (V := W) (W := V) (chi k) (Q.diff.mono pr) (Q.inj.mono pr) mW lW
    (tA.plate.hol.mono sV) (tA.plate.inj.mono sV) hm (tA.plate.lift.1.mono sV) (fun _ _ => rfl) (fun _ _ => rfl) _

variable {C : Set Sample} {θ : ℝ} {Y : Curve} {v t t₀ δ₀ : ℝ} {A' : Curve} {b' : Steps} {G₂ : HField} {φ' : ℂ → ℂ} {a' : ℂ → ℝ} {o' y' ρ' ε' : ℝ} {κ' : ℝ → ℝ}
  {p : ConeProfile} {S : WalkTests} {x : DiskPair} {X : Curve} {h : ℝ} {Φ : SphereMap} {U : Region} {a : ℂ → ℝ} {G : HField}

/-- **The fields of the two walks.** -/
theorem cnr_fld (hC : Corner p S x X t t₀ Φ U a h G)
    (L : Look C (dual p.K) θ p.coverHeight (base p x (win (H ∩ ball (t₀ : ℂ) δ₀))) Y .left v t₀ A' b' G₂ φ' a' o' y' ρ' ε' κ')
    (hi : InjOn (localCoord coneProjection) (H ∩ ball (t₀ : ℂ) δ₀)) (Q : Cnr ψ (fun w => a (w + 1) - a' (ψ w)) r T y')
    (val : ∀ w ∈ ball (-1 : ℂ) r, w ∈ Hbar → ψ w ∈ ball (y' : ℂ) ρ' ∧ φ' (ψ w) = localCoord Φ (w + 1)) :
    restrictField (win (H ∩ ball (-1 : ℂ) r)) (moveField hWin ((1 : ℝ) : ℂ) 0 G) =
      coordField (win (H ∩ ball (-1 : ℂ) r)) ψ (fun w => a (w + 1) - a' (ψ w)) (chi (dual p.K)) G₂ := by
  have hF := corner_flat hC
  set W := win (H ∩ ball (t₀ : ℂ) δ₀) with hW
  set V := win (H ∩ ball (-1 : ℂ) r) with hV
  set V₂ := win (H ∩ ball (y' : ℂ) ρ') with hV₂
  have pW : points W = H ∩ ball (t₀ : ℂ) δ₀ := N61_3Fin.pts isOpen_ball
  have pV : points V = H ∩ ball (-1 : ℂ) r := N61_3Fin.pts isOpen_ball
  have p2 : points V₂ = H ∩ ball (y' : ℂ) ρ' := N61_3Fin.pts isOpen_ball
  have inV : ∀ {w}, w ∈ points V → w ∈ H ∧ w ∈ ball (-1 : ℂ) r := fun {w} hw => by rwa [pV] at hw
  have eF : localCoord (Φ ∘ tr1) = fun w => localCoord Φ (w + 1) := funext shift_coord
  have m3 : MapsTo ψ (points V) (points V₂) := fun w hw => by
    obtain ⟨h1, h2⟩ := inV hw
    rw [p2]; exact ⟨(Q.up w h2 h1).1, (val w h2 (H_sub h1)).1⟩
  have m2 : MapsTo φ' (points V₂) (points W) := fun w hw => by rw [p2] at hw; exact (L.up w hw.2 hw.1).2
  have sV : V ≤ wallWin := fun w hw => by
    obtain ⟨h1, h2⟩ := inV hw
    exact ⟨ball_subset_ball (Q.one.trans one_le_two) h2, h1⟩
  have hin : ∀ w ∈ H, w + 1 ∈ H := fun w hw => up_one hw
  have e1 : restrictField V (moveField hWin ((1 : ℝ) : ℂ) 0 G) = coordField V (localCoord (Φ ∘ tr1)) (fun w => a (w + 1)) (chi (dual p.K)) (base p x W) := by
    refine pass_fld (U := U) (f := Φ ∘ tr1) (fun w hw => ?_) ?_ (fun w hw => ?_) (fun w hw w' hw' e => ?_) (fun w hw => ?_) hC.cone (shift_lift hC).1 wall_le sV (shift_field hC)
      (fun w hw => ?_) hi
    · show Φ (tr1 (pt w)) = _
      rw [tr1_pt, hC.fin_pt (H_sub (up_one hw)), shift_coord]
    · rw [eF]; exact hF.hol.comp (by fun_prop) fun w hw => up_one hw
    · rw [shift_coord]; exact hF.up (up_one hw)
    · rw [shift_coord, shift_coord] at e
      exact add_right_cancel (hF.inj (H_sub (up_one hw)) (H_sub (up_one hw')) e)
    · show Φ (tr1 (pt w)) ∈ U
      rw [tr1_pt]; exact hC.chart.1.1.2.2.1.mapsTo ⟨_, up_one hw, rfl⟩
    · obtain ⟨h1, h2⟩ := inV hw
      obtain ⟨h3, h4⟩ := val w h2 (H_sub h1)
      have h5 := m2 (m3 hw)
      rw [pW, h4] at h5
      rw [shift_coord]; exact h5.2
  have b2 : points V₂ ⊆ ball (y' : ℂ) ρ' := by rw [p2]; exact inter_subset_right
  have b3 : points V ⊆ ball (-1 : ℂ) r ∩ H := by rw [pV, inter_comm]
  have l2 : ContinuousOn a' (points V₂) := L.lift.1.mono (by rw [p2, inter_comm])
  have l3 := Q.lift.1.mono b3
  have e2 : coordField V ψ (fun w => a (w + 1) - a' (ψ w)) (chi (dual p.K)) G₂ = coordField V ψ (fun w => a (w + 1) - a' (ψ w)) (chi (dual p.K)) (restrictField V₂ G₂) :=
    (N25_6Fin.pullAdd_restr (Q.diff.mono b3) (Q.inj.mono b3) m3 (N61_3Fin.win_sub isOpen_ball) (continuousOn_const.mul l3) G₂).symm
  rw [e1, e2, L.fld]
  exact (N14_1.coordField_comp_on (chi (dual p.K)) (L.diff.mono b2) (L.inj.mono b2) m2 l2 (Q.diff.mono b3) (Q.inj.mono b3) m3 l3
    (fun w hw => by rw [shift_coord]; exact (val w (inV hw).2 (H_sub (inV hw).1)).2) (fun w _ => by dsimp only; ring) _).symm

end IGBlueprint.Lib.N72_8Fin.Gmx
