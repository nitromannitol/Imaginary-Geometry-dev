import IGBlueprint.Lib.N72_8FinFscMap
import IGBlueprint.Lib.N72_8FinFscPic
import IGBlueprint.Lib.N72_8FinFtrDefs
import IGBlueprint.Lib.N72_8FinFtrOld
import IGBlueprint.Lib.N72_8FinCprDefs
import IGBlueprint.Lib.N72_8FinCprGeo
import IGBlueprint.Lib.N72_7FinKcaPic

/-!
# Node 72.8: the stages at the foot and at its copy, from one picture (not random)

At the critical weight the picture of 72.7 lives near `1 + foot` (`Fkr.SpotP`). One stage which follows the outer edge there (`Held`) gives both: seen through the picture itself it is
`BackAt` for the left bank at the copy of the foot (`copy_of_held`); seen through the picture one turn down, in the field which is higher by `π χ`, it is `FootAt` for the right bank at the
foot (`foot_of_held`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Fsc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good real_cl)
open IGBlueprint.Lib.N72_5Fin (WalkTests fr turn_fr passageField)
open IGBlueprint.Lib.N72_7Fin (Cur map_tr)
open IGBlueprint.Lib.N72_7Fin.Fot (oc)
open IGBlueprint.Lib.N72_7Fin.Fkr (cp SpotP OuterP Copied)
open IGBlueprint.Lib.N72_7Fin.Kca

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision} {g : HField} {φ : SphereMap} {e : ℂ → ℝ} {V : Window} {O : Region}
  {Q v₀ v₁ σ₀ σ₁ t : ℝ} {E : Set (Word × (Stage × HField))}

/-- A stage in `E` follows the end of `A` to `Q`. -/
def Held (K : ℝ) (E : Set (Word × (Stage × HField))) (g : HField) (Q : ℝ) (A : Curve) : Prop :=
  ∃ x₀ q' w Z G f η y ρ r₁ P, q' + x₀ = -Q⁻¹ ∧ (w, (Z, G)) ∈ E ∧
    StgS (dual K) (Side.left).θ (moveField hWin ((x₀ : ℝ) : ℂ) 0 (centeredOut (dual K) g)) w Z G f η y q' ρ r₁ P ∧
      ∃ r ∈ Ico (0 : ℝ) 1, ∃ r' ∈ Ico (0 : ℝ) 1, (P.part r' 1).map (fr x₀) = A.part r 1

/-- The moved field and a constant. -/
theorem move_shift (x₀ c : ℝ) (h : HField) : moveField hWin (x₀ : ℂ) 0 (shift h c) = shift (moveField hWin (x₀ : ℂ) 0 h) c := by
  have hW : points hWin = H := N4_1.points_hWin
  unfold moveField
  have key := N21_2Fin.pullAdd_shift (V := hWin) (U := hWin) (f := fun z : ℂ => z + (x₀ : ℂ)) (g := fun _ => 0) (g' := fun _ => 0)
    (differentiable_id.add_const _).differentiableOn (add_left_injective _).injOn (hW ▸ tr_H x₀) continuousOn_const c 0 (fun _ _ => (sub_zero _).symm) h
  rwa [sub_zero] at key

/-- **One turn down**: the angle of the right side in the field which is higher by `π χ`. -/
theorem StgS.down {k x₀ y q ρ r₁ : ℝ} {h : HField} {w : Word} {Z : Stage} {G : HField} {f : ℂ → ℂ} {η : ℂ → ℝ} {P : Curve}
    (T : StgS k (Side.left).θ (moveField hWin (x₀ : ℂ) 0 h) w Z G f η y q ρ r₁ P) :
    StgS k (Side.right).θ (moveField hWin (x₀ : ℂ) 0 (shift h (π * chi k))) w Z G f η y q ρ r₁ P := by
  refine { T with fld := fun U hU => ?_ }
  rw [T.fld U hU, move_shift, N27_3K8.shift_shift]
  congr 2
  simp only [Side.θ, Side.sign]; ring

/-- **The clock of the old right side over the base.** -/
theorem base_of (hg : Good p x.1) (hd : Cur p S x d) (h : SpotP p (x.1.W (T p x.1)) d g φ e V O Q v₀ v₁ σ₀ σ₁) :
    ∃ ε > 0, ∃ M : ℝ → ℝ, M (-Q⁻¹) = 1 + d.foot ∧ (∀ u ∈ Ioo (-Q⁻¹ - ε) (-Q⁻¹ + ε), φ (exchange (realPt u)) = realPt (M u)) ∧
      ∀ (u : ℝ → ℝ) (I : Set ℝ), ContinuousOn u I → StrictMonoOn u I → MapsTo u I (Ioo (-Q⁻¹ - ε) (-Q⁻¹ + ε)) →
        ∃ ν, ContinuousOn ν I ∧ StrictAntiOn ν I ∧ MapsTo ν I (Ioo 0 1) ∧ ∀ v ∈ I, (d.old .right).run (ν v) = d.embed (realPt (M (u v) - 1)) := by
  obtain ⟨ε, hε, P, p1, p2, p3, p4⟩ := spot_line h
  have hQ := h.extr.pos
  have hq : -Q⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 hQ)
  have c1 : ∀ᶠ u in 𝓝 (-Q⁻¹), u < 0 ∧ -u⁻¹ ∈ Ioo (Q - ε) (Q + ε) := by
    have c0 : ContinuousAt (fun u : ℝ => -u⁻¹) (-Q⁻¹) := (continuousAt_inv₀ hq.ne).neg
    have e0 : -(-Q⁻¹)⁻¹ = Q := by rw [inv_neg, neg_neg, inv_inv]
    exact (gt_mem_nhds hq).and (c0.eventually (by show Ioo (Q - ε) (Q + ε) ∈ 𝓝 (-(-Q⁻¹)⁻¹); rw [e0]; exact Ioo_mem_nhds (by linarith) (by linarith)))
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 c1
  have h2 : ∀ u ∈ Ioo (-Q⁻¹ - δ) (-Q⁻¹ + δ), u < 0 ∧ -u⁻¹ ∈ Ioo (Q - ε) (Q + ε) := fun u hu => h1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
  refine ⟨δ, hδ, fun u => P (-u⁻¹), by show P (-(-Q⁻¹)⁻¹) = _; rw [inv_neg, neg_neg, inv_inv, p3], fun u hu => ?_, fun u I a1 a2 a3 => ?_⟩
  · rw [← (p4 _ (h2 u hu).2).1]
    congr 1
    show exchange (pt (u : ℂ)) = pt _
    rw [N33_1Fin.exchange_pt (by exact_mod_cast (h2 u hu).1.ne)]; push_cast; rfl
  · refine Ftr.old_clock hg hd (m := fun v => P (-(u v)⁻¹) - 1) ?_ (fun v hv v' hv' hvv => ?_) fun v hv => ?_
    · exact (p1.comp (a1.inv₀ fun v hv => (h2 _ (a3 hv)).1.ne).neg fun v hv => (h2 _ (a3 hv)).2).sub continuousOn_const
    · have h3 := (h2 _ (a3 hv')).1
      have h4 : -(u v)⁻¹ < -(u v')⁻¹ := neg_lt_neg ((inv_lt_inv_of_neg h3 (h2 _ (a3 hv)).1).2 (a2 hv hv' hvv))
      exact sub_lt_sub_right (p2 (h2 _ (a3 hv)).2 (h2 _ (a3 hv')).2 h4) _
    · have h3 := (p4 _ (h2 _ (a3 hv)).2).2
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

/-- The first part of the left wall is on the left bank up to the copy of the foot. -/
theorem wall_left (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) (ht : t ∈ Ioo (0 : ℝ) 1) (h : (banks p x .left).run t = d.embed (realPt (1 + d.foot)))
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1) (h1 : (d.walls .left).run t₁ = realPt (1 + d.foot)) : ∀ u ∈ Icc 0 t₁, d.embed ((d.walls .left).run u) ∈ (banks p x .left).run '' Icc 0 t := by
  obtain ⟨hb, -⟩ := bank_half hs .left
  obtain ⟨c, hc, -, h0⟩ := wall_part hg hp hs hd .left
  have hE := N72_7Fin.emb_cont hd.rcd
  have hW : (d.walls .left).trace ⊆ closure half := (hd.root.walls .left).2.2.1.trans hd.root.sub
  have hF : ContinuousOn (fun u => d.embed ((d.walls .left).run u)) (Icc 0 1) :=
    hE.comp (N17_2Window.continuous_run _).continuousOn fun u hu => hW ⟨u, hu, rfl⟩
  obtain ⟨τ, hτ⟩ := N62_7Fin.exists_clocked hF
  have hrun : ∀ w ∈ Icc (0 : ℝ) 1, (banks p x .left).run (c * τ w) = d.embed ((d.walls .left).run w) := fun w hw => by
    rw [← hτ.run w hw, ← N17_1Fin.part_run _ ⟨hc.1.le, hc.2.le⟩ (hτ.maps hw), h0]; rfl
  have mI : ∀ w ∈ Icc (0 : ℝ) 1, c * τ w ∈ Icc (0 : ℝ) 1 := fun w hw => ⟨mul_nonneg hc.1.le (hτ.maps hw).1, (mul_le_of_le_one_right hc.1.le (hτ.maps hw).2).trans hc.2.le⟩
  have h1I := Ioo_subset_Icc_self ht₁
  have h2 : c * τ t₁ = t := hb (mI _ h1I) (Ioo_subset_Icc_self ht) (by rw [hrun _ h1I, h1, h])
  intro u hu
  have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans ht₁.2.le⟩
  exact ⟨c * τ u, ⟨(mI u huI).1, by rw [← h2]; exact mul_le_mul_of_nonneg_left (hτ.mono huI h1I hu.2) hc.1.le⟩, hrun u huI⟩

/-- A point of the bank which is not real is a point of the half-plane. -/
theorem pt_up (hs : shape p x (banks p x)) (s : Side) (ht : t ∈ Ioo (0 : ℝ) 1) (h : (banks p x s).run t ∉ range realPt) : ∃ P₀ ∈ H, (banks p x s).run t = pt P₀ := by
  obtain ⟨Xs, -, -, Xsub⟩ := bank_half hs s
  rcases N7_3Fin.closed_cases (Xsub ⟨t, Ioo_subset_Icc_self ht, rfl⟩) with ⟨z, hz, h1⟩ | h1 | ⟨u, h1⟩
  · exact ⟨z, hz, h1.symm⟩
  · obtain ⟨-, hf⟩ := N72_7Fin.bank_ends hs s
    exact absurd (Xs (Ioo_subset_Icc_self ht) ⟨zero_le_one, le_rfl⟩ (h1.trans hf.symm)) ht.2.ne
  · exact absurd ⟨u, h1.symm⟩ h

/-- The end of `A` in the frame of the program. -/
theorem end_mem {A P : Curve} {x₀ r r' : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (hr' : r' ∈ Ico (0 : ℝ) 1) (eP : (P.part r' 1).map (fr x₀) = A.part r 1) {s : Sph} (hs : s ∈ P.run '' Icc r' 1) :
    fr x₀ s ∈ A.trace := by
  have h1 : fr x₀ s ∈ (A.part r 1).trace := by
    rw [← eP, map_tr (turn_fr x₀).cont.continuousOn]
    refine ⟨s, ?_, rfl⟩
    rw [N15_1.trace_part _ hr'.1 hr'.2.le le_rfl]; exact hs
  rw [N15_1.trace_part A hr.1 hr.2.le le_rfl] at h1
  exact image_mono (Icc_subset_Icc hr.1 le_rfl) h1

theorem ex_Q (h : SpotP p (x.1.W (T p x.1)) d g φ e V O Q v₀ v₁ σ₀ σ₁) : exchange (realPt (-Q⁻¹)) = realPt Q := by
  show exchange (pt ((-Q⁻¹ : ℝ) : ℂ)) = pt _
  rw [N33_1Fin.exchange_pt (by exact_mod_cast (neg_ne_zero.2 (inv_ne_zero h.extr.pos.ne')))]
  congr 1; push_cast; rw [inv_neg, neg_neg, inv_inv]

/-- **The stage at the foot.** -/
theorem foot_of_held (hp : Fit p) (hc : p.c = crit p.K) (hg : Good p x.1) (hs : shape p x (banks p x)) (hd : Cur p S x d) (hC : Copied d) {N : Set Sph}
    (n1 : ∀ z ∈ N, z ∈ closure half → coneProjection (d.embed z) ∈ disc) (n2 : ∀ z ∈ N, z ≠ pole) (n3 : InjOn IGBlueprint.ConeCollision.raw N)
    (hX : (cp p.K g).trace ⊆ closure half) (h : SpotP p (x.1.W (T p x.1)) d g φ e V O Q v₀ v₁ σ₀ σ₁) (hN : dph φ '' closure half ⊆ N)
    (hW : ∀ A, OuterP (cp p.K g) Q v₁ A → Held p.K E g Q A) (ht : t ∈ Ioo (0 : ℝ) 1) (et : (banks p x .right).run t = d.embed (realPt d.foot)) :
    FootAt p x d E (banks p x .right) t := by
  obtain ⟨A, hO, hAw⟩ := spot_outer hp hc hd.root hC hX h
  obtain ⟨x₀, q', w, Z, G, f, η, y, ρ, r₁, P, hqx, hmem, T, r, hr, r', hr', eP⟩ := hW A hO
  obtain ⟨-, cΦ, hcone, harg, hfree, hpas⟩ := down_of hp hc hg hd n1 n2 n3 h hN
  have hV : V ≤ hWin := fun z hz => by
    have h1 : pt z ∈ O ∩ half := h.win ▸ ⟨z, hz, rfl⟩
    show z ∈ points hWin
    rw [N4_1.points_hWin]; exact N17_2Chart.mem_half.1 h1.2
  have hfld : restrictField V (shift (centeredOut (dual p.K) g) (π * chi (dual p.K))) = restrictField V (passageField p x (oc d (dph φ))
      (N72_7Fin.Fnr.arF x.1.W (N72_3Fin.T p x.1) (localCoord (dph φ ∘ exchange)) e)) := by
    rw [hpas, N14_1.restrictField_shift_H hV, N14_1.restrictField_shift_H hV, h.field]
  have hψ : ∀ u v : ℝ, φ (exchange (realPt u)) = realPt v → oc d (dph φ) (realPt u) = d.embed (realPt (v - 1)) := fun u v h1 => by
    show d.embed (translate (-1) (φ (exchange (realPt u)))) = _
    rw [h1]; congr 1; show pt _ = pt _; push_cast; rfl
  have Φ0 : oc d (dph φ) (realPt (-Q⁻¹)) = (banks p x .right).run t := by
    rw [hψ _ _ (by rw [ex_Q h, h.foot]), et]; congr 2; ring
  have Xs := (bank_half hs .right).1
  have hup := pt_up hs .right ht (by rw [← Φ0]; exact hfree _ (N3_2.mapsTo_exchange (real_cl _)))
  obtain ⟨t₀, ht₀, t₁, ht₁, B1, B2, -⟩ := N72_7Fin.Fnr.bank_split hg hs hd
  have ett : t = t₀ := Xs (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht₀) (et.trans B1.symm)
  have wallB : ∀ y ∈ (d.walls .right).trace, d.embed y ∈ (banks p x .right).run '' Icc 0 t := fun y hy => by
    rw [ett, ← N15_1.trace_part _ le_rfl ht₀.1.le ht₀.2.le, B2, map_tr ((N72_7Fin.emb_cont hd.rcd).mono fun z hz => by obtain ⟨s, hs, rfl⟩ := hz; exact N72_7Fin.Fca.wall_cl hd.root hs)]
    exact ⟨y, hy, rfl⟩
  obtain ⟨ε, hε, M, M0, M1, M2⟩ := base_of hg hd h
  obtain ⟨R, W, l, σ, u, H⟩ := rode_of cΦ harg hcone h.opn h.win h.here hfld Xs ht Φ0 hup hqx hε T.down ⟨r', hr', fun s hs => wallB _ (hAw _ (end_mem hr hr' eP hs))⟩
  obtain ⟨ν, o1, o2, o3, o4⟩ := M2 u R.base H.uc H.um H.ui
  exact ⟨w, Z, G, R, W, l, σ, ν, hmem, H.rad, H.read, H.cont, H.inj, H.diff, H.lift, H.up, H.proj, H.fld, H.time, H.clk, H.mono, H.maps, H.at_, H.run, o1,
    fun a ha b hb hab => o2 ha hb (by rw [H.side] at hab; have : (1 : ℝ) * a < 1 * b := hab; linarith), o3,
    fun v hv => by rw [H.line v hv, hψ _ _ (M1 _ (H.ui hv)), o4 v hv]⟩

/-- **The stage at the copy of the foot.** -/
theorem copy_of_held (hp : Fit p) (hc : p.c = crit p.K) (hg : Good p x.1) (hs : shape p x (banks p x)) (hd : Cur p S x d) (hC : Copied d) {N : Set Sph}
    (n1 : ∀ z ∈ N, z ∈ closure half → coneProjection (d.embed z) ∈ disc) (n2 : ∀ z ∈ N, z ≠ pole) (n3 : InjOn IGBlueprint.ConeCollision.raw N)
    (hX : (cp p.K g).trace ⊆ closure half) (h : SpotP p (x.1.W (T p x.1)) d g φ e V O Q v₀ v₁ σ₀ σ₁) (hN : φ '' closure half ⊆ N)
    (hW : ∀ A, OuterP (cp p.K g) Q v₁ A → Held p.K E g Q A) (ht : t ∈ Ioo (0 : ℝ) 1) (et : (banks p x .left).run t = d.embed (realPt (1 + d.foot))) :
    BackAt p x d .left E (banks p x .left) t (d.embed (realPt d.foot)) := by
  obtain ⟨A, hO, hAw⟩ := spot_outer hp hc hd.root hC hX h
  obtain ⟨x₀, q', w, Z, G, f, η, y, ρ, r₁, P, hqx, hmem, T, r, hr, r', hr', eP⟩ := hW A hO
  obtain ⟨cΦ, hcone, harg, hfree, hpas⟩ := pict_of hp hg hd n1 n2 n3 (spot_cht h) h.turn hN
  have hfld := h.field.trans (congrArg (restrictField V) hpas.symm)
  have hψ : ∀ u v : ℝ, φ (exchange (realPt u)) = realPt v → oc d φ (realPt u) = d.embed (realPt v) := fun u v h1 => congrArg d.embed h1
  have Φ0 : oc d φ (realPt (-Q⁻¹)) = (banks p x .left).run t := by rw [hψ _ _ (by rw [ex_Q h, h.foot]), et]
  have Xs := (bank_half hs .left).1
  have hup := pt_up hs .left ht (by rw [← Φ0]; exact hfree _ (N3_2.mapsTo_exchange (real_cl _)))
  obtain ⟨t₁, ht₁, w1, -, -, w4⟩ := wall_split hp hc hd.root hC
  have wallB := wall_left hg hp hs hd ht et ht₁ w1
  obtain ⟨ε, hε, M, M0, M1, M2⟩ := base_of hg hd h
  obtain ⟨R, W, l, σ, u, H⟩ := rode_of cΦ harg hcone h.opn h.win h.here hfld Xs ht Φ0 hup hqx hε T ⟨r', hr', fun s hs => by
    have h1 : φ (fr x₀ s) ∈ (d.walls .left).run '' Icc 0 t₁ := by
      rw [w4]
      refine ⟨_, hAw _ (end_mem hr hr' eP hs), ?_⟩
      generalize φ (fr x₀ s) = y
      induction y using OnePoint.rec with
      | infty => rfl
      | coe z => show pt (z + -1 + 1) = pt z; congr 1; ring
    obtain ⟨u, hu, h2⟩ := h1
    show d.embed (φ (fr x₀ s)) ∈ _
    rw [← h2]; exact wallB u hu⟩
  obtain ⟨ν, o1, o2, o3, o4⟩ := M2 u R.base H.uc H.um H.ui
  have hr0 := H.rad
  have cI : R.center ∈ R.base := ⟨by linarith, by linarith⟩
  refine ⟨w, Z, G, R, W, l, σ, ν, hmem, ⟨H.rad, H.read, H.cont, H.inj, H.diff, H.lift, H.up, H.proj, H.fld, H.time, H.clk, H.mono, H.maps, H.at_, H.run, o1,
    fun a ha b hb hab => o2 ha hb (by rw [H.side] at hab; have : (1 : ℝ) * a < 1 * b := hab; linarith), o3,
    fun v hv => by rw [H.line v hv, hψ _ _ (M1 _ (H.ui hv)), o4 v hv, Cpr.proj_down hd.rcd]⟩, ?_⟩
  rw [o4 _ cI, H.u0, M0]; congr 2; ring

end IGBlueprint.Lib.N72_8Fin.Fsc
