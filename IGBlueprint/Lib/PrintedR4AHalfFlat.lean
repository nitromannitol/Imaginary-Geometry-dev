import IGBlueprint.Lib.N28_2Proof
import IGBlueprint.Lib.N29_12Fin
import IGBlueprint.Lib.N29_12FinRuleB
import IGBlueprint.Lib.N29_12FinTrans
import IGBlueprint.Lib.N43_1FinRay
import IGBlueprint.Lib.N43_2FinAsm
import IGBlueprint.Lib.PrintedR4AHalfFollow
import IGBlueprint.Lib.PrintedR4AHalfNear

/-!
# Half discs at real points: the ordinary field near the point

`exists_flat`: near a real point at which the data do not change, the field with a singularity carries a field
with constant boundary data whose lines are the lines of the given field, as long as these stay in the half ball.

The field with constant data is `Φ g` of `exists_shift`. In a window with compact closure it is a good plane field up
to the period, `follow_flat` compares the line with the singularity with the line of this plane field, and
`start_plane` compares the latter with the line of the half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.PrintedIV.HalfDisc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay} {hk : flowing k} {hG : PlaneGraph (sd k)}

/-! ## The line of the half-plane is read by the local graph maps -/

theorem ae_pd_half (hk : flowing k) (hG : PlaneGraph (sd k)) (c φ : ℝ) {q : ℂ} (hq : q ∈ points hWin) :
    ∀ᵐ g ∂(flat c).law, Pd hk hG φ q g (halfRay k φ (flat c) q g) := by
  have hb : (flat c).valid := N27_1Q3.flat_valid c
  obtain ⟨hHG, hHt, hHc, -⟩ := N43_1Fin.half_greenian
  have hm : Harmonic (points hWin) (flat c).mean := (N25_6Fin.mean_spec hb).1
  have hs := (N43_2Fin.version (θ := φ) hk hb hq).2
  have hlaw := N43_1Fin.sample_proper hHt hs
  have hE := N43_1Fin.exitLaws_around hk hHG hHt hHc hm hq (φ * (sd k).σ)
  have hU := N30_2Around.properData_around (φ * (sd k).σ) hHG hHt hHc hm hq
  have h3 : ∀ᵐ g ∂(flat c).law, ∀ a b, Pr (cw a) (cw b) → insideCompactly (cw b) (around hWin q) →
      lg hk hG (cw a) (cw b) (reduceField (sd k).r
        (restrictField (cw b) (moveField (around hWin q) q (φ * (sd k).σ) g))) =
          (Ray.stop (around hWin q) (cw a) (halfRay k φ (flat c) q g)).exitPath (cw a) := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    by_cases h : Pr (cw a) (cw b) ∧ insideCompactly (cw b) (around hWin q)
    · have hW : exitWindow (cw a) (around hWin q) := ⟨h.1.1, h.1.2.1, h.1.2.2.2.1.1,
        h.1.2.2.2.1.2.trans (subset_closure.trans h.2.2)⟩
      have h4 := N25_1Fin.law_stop hE hlaw hW
      have h5 := ae_exit_local hk hG hU h.1 h.2
      rw [← h4.2] at h5
      exact (ae_of_ae_map h4.1 h5).mono fun _ h6 _ _ => h6
    · exact ae_of_all _ fun _ h1 h2 => absurd ⟨h1, h2⟩ h
  filter_upwards [N25_1Fin.rg_proper hE hlaw, N43_2Fin.ae_fine_half (θ := φ) hk hb hq, h3] with g h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-! ## The field in a window is a good plane field -/

/-- In every window with compact closure the field is, up to the period, a plane field with the property `P`. -/
def Carried (k : ℝ) {U : Window} (P : PlaneField → Prop) (f : Fld U) : Prop :=
  ∀ c, (points (cw c)).Nonempty → insideCompactly (cw c) U →
    ∃ H, P H ∧ fieldCongr (sd k).r (restrictField (cw c) f) (restrictField (cw c) H)

theorem ae_carried (hk : flowing k) (c : ℝ) {z : ℂ} (hz : z ∈ points hWin) {P : PlaneField → Prop}
    (hP : ∀ᵐ H ∂plaw (sd k), P H) :
    ∀ᵐ g ∂(flat c).law, Carried k P (moveField (around hWin z) z 0 g) := by
  have hb : (flat c).valid := N27_1Q3.flat_valid c
  obtain ⟨hHG, hHt, hHc, -⟩ := N43_1Fin.half_greenian
  have hm : Harmonic (points hWin) (flat c).mean := (N25_6Fin.mean_spec hb).1
  have hm0 : ContinuousOn (flat c).mean (points hWin) := fun w hw =>
    (hm w hw).1.continuousAt.continuousWithinAt
  have hU := N30_2Around.properData_around 0 hHG hHt hHc hm hz
  simp only [add_zero] at hU
  have hfit : (Background.proper (around hWin z) fun w => (flat c).mean (w + z)).fits (sd k) :=
    ⟨.inl ⟨hU.1, hU.2.2.2.1, hU.2.2.2.2, rfl⟩, hU.2.1, fun h => absurd h hU.2.2.2.1⟩
  have h1 := ae_carry_fld (good hk) hfit hP
  have e : (Background.proper (around hWin z) fun w => (flat c).mean (w + z)).law =
      (gffLaw hWin (flat c).mean).map (moveField (around hWin z) z 0) := by
    rw [moveField_law hHG hm0]
    simp only [add_zero]
    exact ite_eq_right hU.2.2.2.1
  rw [e] at h1
  have hM : Measurable (moveField (around hWin z) z 0 : HField → Fld (around hWin z)) :=
    measurable_moveField around_maps
  exact ae_of_ae_map hM.aemeasurable h1

/-! ## A plane field seen from another point -/

theorem fc_moved {U W : Window} {z : ℂ} {c r : ℝ} (hW : ∀ w ∈ points W, w + z ∈ points U) {h h' : Fld U}
    (H : fieldCongr r h h') : fieldCongr r (moveField W z c h) (moveField W z c h') := by
  obtain ⟨j, rfl⟩ := H
  exact ⟨j, move_shift hW _ _⟩

theorem nf_back (r c : ℝ) (w z : ℂ) (H : PlaneField) :
    nf r (w + z) c (moveField ⊤ (-z) 0 H) = nf r w c H := by
  have h : moveField ⊤ (w + z) c (moveField ⊤ (-z) 0 H) = moveField ⊤ w c H := by
    refine N25_2.fld_ext fun φ => ?_
    rw [moveField_apply (maps_top (w + z)), moveField_apply (maps_top (-z)), moveField_apply (maps_top w)]
    have e : bk (-z) (maps_top (-z)) (bk (w + z) (maps_top (w + z)) φ) = bk w (maps_top w) φ := by
      ext v
      rw [bk_apply, bk_apply, bk_apply]
      congr 1
      ring
    rw [e, zero_mul, add_zero]
  exact congrArg (reduceField r) h

theorem ray_back (φ : ℝ) (w z : ℂ) (H : PlaneField) :
    ray F φ (w + z) (moveField ⊤ (-z) 0 H) = ray F φ w H := congrArg F (nf_back _ _ w z H)

theorem ln_back (φ : ℝ) (w z : ℂ) (H : PlaneField) (s : ℝ) :
    ln F φ (w + z) (moveField ⊤ (-z) 0 H) s = ln F φ w H s + z := by
  show (ray F φ (w + z) (moveField ⊤ (-z) 0 H)).η s + (w + z) = (ray F φ w H).η s + w + z
  rw [ray_back, add_assoc]

theorem rd_back {φ : ℝ} {w : ℂ} (z : ℂ) {H : PlaneField} (h : Rd hk hG F φ w H) :
    Rd hk hG F φ (w + z) (moveField ⊤ (-z) 0 H) := by
  refine ⟨?_, fun a b hP => ?_⟩
  · rw [ray_back]; exact h.nice
  · rw [nf_back, ray_back]; exact h.read a b hP

/-- The congruence in a window, seen from the half-plane. -/
theorem fc_back {z : ℂ} {N : Window} (hN : N ≤ around hWin z) {r : ℝ} {g : HField} {H : PlaneField}
    (h : fieldCongr r (restrictField N (moveField (around hWin z) z 0 g)) (restrictField N H)) :
    fieldCongr r (restrictField (around N (-z)) g) (restrictField (around N (-z)) (moveField ⊤ (-z) 0 H)) := by
  have hN' : around N (-z) ≤ hWin := fun v hv => by
    have h1 := around_maps _ (hN (around_maps v hv))
    rwa [neg_add_cancel_right] at h1
  have h1 := fc_moved (W := around N (-z)) (z := -z) (c := 0) around_maps h
  rw [move_restrict hN hN' maps_around around_maps, move_restrict le_top le_top (maps_top (-z)) around_maps,
    move_undo] at h1
  exact h1

/-! ## The change of time -/

/-- **The line of the plane field is a line of the half-plane**, along a change of time. -/
theorem flat_time {z w : ℂ} {φ : ℝ} {γ : Ray} {g : HField} {H : PlaneField} {N : Window}
    (hN : N ≤ around hWin z)
    (hc : fieldCongr (sd k).r (restrictField N (moveField (around hWin z) z 0 g)) (restrictField N H))
    (hP : Pd hk hG φ (w + z) g γ) (hR : Rd hk hG F φ w H) {a : ℝ → ℂ} {T : ℝ} (hT : 0 < T) {σ : ℝ → ℝ}
    (h0 : σ 0 = 0) (hσ : Fol a (ini w (ln F φ w H) 0) 0 T σ) (ha : ∀ t ∈ Icc 0 T, a t ∈ points N)
    (hw : w ∈ points N) :
    ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ioc 0 T) ∧ ContinuousOn τ (Ioc 0 T) ∧ ∀ t ∈ Ioc 0 T,
      τ t ∈ (Passage.ray hWin (w + z) γ k φ).I ∧ (Passage.ray hWin (w + z) γ k φ).pos (τ t) = a t + z := by
  have hsub : Ioc 0 T ⊆ Icc 0 T := Ioc_subset_Icc_self
  have hpos : ∀ t ∈ Ioc 0 T, 0 < σ t := fun t ht => by
    rw [← h0]; exact hσ.mono ⟨le_rfl, hT.le⟩ (hsub ht) ht.1
  have hTT : T ∈ Ioc 0 T := ⟨hT, le_rfl⟩
  have hle : ∀ t ∈ Ioc 0 T, Real.log (σ t) ≤ Real.log (σ T) := fun t ht =>
    Real.log_le_log (hpos t ht) (hσ.mono.monotoneOn (hsub ht) (hsub hTT) ht.2)
  have hread : ∀ t ∈ Ioc 0 T, ln F φ w H (Real.log (σ t)) = a t := fun t ht => by
    have h1 := hσ.pos t (hsub ht)
    rwa [ini_pos (hpos t ht), zero_add] at h1
  have hmem : ∀ v : ℂ, v + z ∈ points (around N (-z)) ↔ v ∈ points N := fun v => by
    rw [IGBlueprint.Lib.N25_1Fin.mem_around, add_neg_cancel_right]
  have hN' : around N (-z) ≤ hWin := fun v hv => by
    have h1 := around_maps _ (hN (around_maps v hv))
    rwa [neg_add_cancel_right] at h1
  have hpast : ∀ s ≤ Real.log (σ T),
      ln F φ (w + z) (moveField ⊤ (-z) 0 H) s ∈ points (around N (-z)) := fun s hs => by
    rw [ln_back, hmem]
    have h1 : Real.exp s ∈ Icc (σ 0) (σ T) := by
      rw [h0]
      exact ⟨(Real.exp_pos s).le, (Real.exp_le_exp.2 hs).trans_eq (Real.exp_log (hpos T hTT))⟩
    obtain ⟨t, ht, h2⟩ := intermediate_value_Icc hT.le hσ.cont h1
    have ht0 : 0 < t := by
      rcases ht.1.eq_or_lt with h3 | h3
      · rw [← h3, h0] at h2
        exact absurd h2 (Real.exp_pos s).ne
      · exact h3
    have h3 := hread t ⟨ht0, ht.2⟩
    rw [h2, Real.log_exp] at h3
    rw [h3]
    exact ha t ht
  obtain ⟨T₁, T', hv, hT', e, he⟩ := start_plane hP (rd_back z hR) hN' (fc_back hN hc) ((hmem w).2 hw) hpast
  -- the change of time on the whole line
  let ρ : ℝ → Iic T₁ := fun s => ⟨min s T₁, mem_Iic.2 (min_le_right _ _)⟩
  have hρ : Continuous ρ := (continuous_id.min continuous_const).subtype_mk _
  have hρ' : ∀ t ∈ Ioc 0 T, ((ρ (Real.log (σ t)) : Iic T₁) : ℝ) = Real.log (σ t) := fun t ht =>
    min_eq_left ((hle t ht).trans hv.le)
  have hlog : ContinuousOn (fun t => Real.log (σ t)) (Ioc 0 T) :=
    (hσ.cont.mono hsub).log fun t ht => (hpos t ht).ne'
  refine ⟨fun t => (e (ρ (Real.log (σ t))) : ℝ), fun s hs t ht hst => ?_, ?_, fun t ht => ?_⟩
  · have h1 : Real.log (σ s) < Real.log (σ t) :=
      Real.log_lt_log (hpos s hs) (hσ.mono (hsub hs) (hsub ht) hst)
    have h2 : ρ (Real.log (σ s)) < ρ (Real.log (σ t)) := by
      rw [← Subtype.coe_lt_coe, hρ' s hs, hρ' t ht]; exact h1
    exact Subtype.coe_lt_coe.2 (e.strictMono h2)
  · exact (continuous_subtype_val.comp (e.continuous.comp hρ)).comp_continuousOn hlog
  · have h1 : (e (ρ (Real.log (σ t))) : ℝ) ∈ N25_6Fin.Alive (around hWin (w + z)) γ :=
      N28_2Fin.low_alive hT' (e (ρ (Real.log (σ t)))).2
    refine ⟨h1, ?_⟩
    have h2 : (Passage.ray hWin (w + z) γ k φ).pos (e (ρ (Real.log (σ t))) : ℝ) =
        N25_6Fin.posAt (around hWin (w + z)) γ (e (ρ (Real.log (σ t))) : ℝ) + (w + z) :=
      N43_1Fin.ray_pos_eq hP.fine h1
    show (Passage.ray hWin (w + z) γ k φ).pos (e (ρ (Real.log (σ t))) : ℝ) = a t + z
    rw [h2, he, hρ' t ht, ln_back, hread t ht]

/-! ## The theorem -/

/-- **An ordinary field near `p`.** Let `Q` be an almost sure property of the field with the constant boundary data
`b.value p`. Almost surely there is one field `g'` with this property such that, for every rational start in the
half ball and every logarithm of it, the line with the singularity is the line of `g'` from the same point, of
the angle `branchAngle`, up to a change of time and as long as the first line stays in the ball. The ball lies
below `z`, and the data do not change in a larger one. -/
theorem exists_flat (k α β θ : ℝ) (z : ℂ) (hk : flowing k) (hα : -chi k < α) (hz : 0 < z.im)
    (b : Steps) (hb : b.valid) (p r r₀ : ℝ) (hr : 0 < r) (hr₀ : r < r₀) (hrz : r₀ ≤ z.im)
    (hd : ∀ x ∈ b.changes, r₀ ≤ |x - p|)
    {Q : HField → Prop} (hQ : ∀ᵐ g' ∂(flat (b.value p)).law, Q g') :
    ∀ᵐ g ∂(moved b α β z).law, ∃ g' : HField, Q g' ∧
      ∀ u : ℂ, ratPoint (Complex.exp u) → Complex.exp u + z ∈ ball (p : ℂ) r ∩ points hWin →
        let A := offGraph (moved b α β z) (.flow k α β) u (θ * chi k) g
        let L := innerLine k (b.value p) (branchAngle k α θ u) (Complex.exp u + z) g'
        ∀ T : ℝ, 0 < T → (∀ t ∈ Icc 0 T, A.pos t + z ∈ ball (p : ℂ) r) →
          ∃ σ : ℝ → ℝ, StrictMonoOn σ (Ioc 0 T) ∧ ContinuousOn σ (Ioc 0 T) ∧
            ∀ t ∈ Ioc 0 T, σ t ∈ L.I ∧ L.pos (σ t) = A.pos t + z := by
  have h273 : Frozen27_3 := frozen27_3
  have h27 : N28_4Fin.Frozen27_5 := frozen27_5
  have h28 : Frozen28_2 := N28_2Proof.n28_2
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 h27 h28 hk
  have hz' : z ∈ points hWin := hz
  have hgood : (Seed.flow k α β).good := (N43_2Fin.frozen28_3 k α β hk hα).1
  -- the field with the singularity is a legal background
  have hfit : (moved b α β z).fits (.flow k α β) := by
    obtain ⟨hHG, hHt, hHc, -⟩ := N43_1Fin.half_greenian
    have hm : Harmonic (points hWin) (mirrorMean b α β z) := IGBlueprint.PrintedIV.harmonic_mirrorMean hb α β hz
    have hU := N30_2Around.properData_around 0 hHG hHt hHc hm hz'
    simp only [add_zero] at hU
    exact ⟨.inl ⟨hU.1, hU.2.2.2.1, hU.2.2.2.2, rfl⟩, hU.2.1, fun h => absurd h hU.2.2.2.1⟩
  -- the properties of the field with constant data
  obtain ⟨Φ, -, hΦ, hΦae⟩ := exists_shift hk hb α β hz hr hr₀ hrz hd
  have hgd : ∀ᵐ H ∂plaw (sd k), ∀ (n : ℕ) (m : ℤ),
      Gd hk hG F (branchAngle k α θ (ratLog n m)) (Complex.exp (ratLog n m)) H :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun m => ae_gd h273 h27 h28 hk hG hF _ _
  have hpd : ∀ᵐ g' ∂(flat (b.value p)).law, ∀ (n : ℕ) (m : ℤ), Complex.exp (ratLog n m) + z ∈ points hWin →
      Pd hk hG (branchAngle k α θ (ratLog n m)) (Complex.exp (ratLog n m) + z) g'
        (halfRay k (branchAngle k α θ (ratLog n m)) (flat (b.value p)) (Complex.exp (ratLog n m) + z) g') := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
    by_cases h : Complex.exp (ratLog n m) + z ∈ points hWin
    · exact (ae_pd_half hk hG (b.value p) _ h).mono fun _ h1 _ => h1
    · exact ae_of_all _ fun _ h1 => absurd h1 h
  have hall := hΦae _ (hQ.and (hpd.and (ae_carried hk (b.value p) hz' hgd)))
  -- the properties of the field with the singularity
  have hgh : ∀ᵐ g ∂(moved b α β z).law, ∀ (n : ℕ) (m : ℤ),
      Gh (p := .flow k α β) hk hG F θ (Complex.exp (ratLog n m)) g :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun m =>
      ae_gh (p := .flow k α β) h273 h27 h28 hgood hk hfit hG hF θ _
  have hcont : ∀ᵐ g ∂(moved b α β z).law, ∀ (n : ℕ) (m : ℤ),
      Complex.exp (ratLog n m) ∈ points (moved b α β z).U →
        (offGraph (moved b α β z) (.flow k α β) (ratLog n m) (θ * chi k) g).continuation
          (.flow k α β) (ratLog n m) (θ * chi k) g := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
    by_cases h : Complex.exp (ratLog n m) ∈ points (moved b α β z).U
    · exact (part_one h273 h27 h28 hgood hk.2 hfit (θ * chi k) h).2.mono fun _ h1 _ => h1.1
    · exact ae_of_all _ fun _ h1 => absurd h1 h
  filter_upwards [hall, hgh, hcont] with g ⟨hg1, hg2, hg3⟩ hg4 hg5
  refine ⟨Φ g, hg1, fun u hu huz => ?_⟩
  -- the logarithm is one of countably many
  obtain ⟨q, hq⟩ := ratPoint_iff.1 hu
  obtain ⟨n, hn⟩ := rs_range q
  obtain ⟨m, rfl⟩ := exists_ratLog (hq.trans hn.symm)
  intro A L T hT hstay
  have huU : Complex.exp (ratLog n m) ∈ points (around hWin z) := N25_6Fin.mem_around_hWin.2 huz.2
  have hA := hg5 n m huU
  have hac : Continuous A.pos := Complex.continuous_exp.comp hA.1.1
  have hAU : ∀ t, A.pos t ∈ points (around hWin z) := fun t => (hA.1.2.2.1 ⟨t, rfl⟩).1
  have hA0 : A.pos 0 = Complex.exp (ratLog n m) := by
    show Complex.exp (A.u 0) = _
    rw [hA.1.2.1 0 le_rfl]
  -- a window about the line
  have hO : IsOpen ({w : ℂ | w + z ∈ ball (p : ℂ) r} ∩ points (around hWin z)) :=
    (isOpen_ball.preimage (continuous_id.add continuous_const)).inter (around hWin z).isOpen
  obtain ⟨c, hKc, -, hcO⟩ := exists_cw (K := A.pos '' Icc 0 T) (isCompact_Icc.image hac)
    ((isConnected_Icc hT.le).image _ hac.continuousOn) hO (by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨hstay t ht, hAU t⟩)
  have hNO := subset_closure.trans hcO
  have hNU : cw c ≤ around hWin z := fun v hv => (hNO hv).2
  have hAN : ∀ t ∈ Icc 0 T, A.pos t ∈ points (cw c) := fun t ht => hKc ⟨t, ht, rfl⟩
  have huN : Complex.exp (ratLog n m) ∈ points (cw c) := hA0 ▸ hAN 0 ⟨le_rfl, hT.le⟩
  have hCut : Cut α β g (moveField (around hWin z) z 0 (Φ g)) (cw c) := by
    refine ⟨hNU, fun v hv => ?_, fun ψ hψ => hΦ g ψ fun w hw => (hNO (hψ w hw)).1⟩
    have h1 := (abs_lt.1 (im_lt_of_ball (hNO hv).1)).2
    rw [Complex.add_im] at h1
    linarith
  obtain ⟨H, hH, hfH⟩ := hg3 c ⟨_, huN⟩ ⟨compact_cw c, fun v hv => (hcO hv).2⟩
  obtain ⟨σ, h0, hσ⟩ := follow_flat hCut hfH (hH n m) (hg4 n m) hA hT hAN
  exact flat_time hNU hfH (hg2 n m huz.2) ((hH n m).rd 0) hT h0 hσ hAN huN

end IGBlueprint.PrintedIV.HalfDisc
