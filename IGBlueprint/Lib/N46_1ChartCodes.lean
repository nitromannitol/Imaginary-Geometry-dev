import IGBlueprint.Lib.N46_1CarriedDefs
import IGBlueprint.Lib.N43_1FinLoc
import IGBlueprint.Lib.N43_4FinPrC
import IGBlueprint.Lib.N43_4FinRay
import IGBlueprint.Lib.N43_3Fin
import IGBlueprint.Lib.N43_3FinMeaB
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N2_3Write
import IGBlueprint.Lib.N7_3FinJoin

/-!
# 46.1, piece T3: the chart codes lie on the arms of the matching pair

A line code of the chart field from `i` is, after the affine map of the half plane, a line code from the point `z`;
that one is the half ray from `z` up to its exit from the window, and the half ray is the first part of the arm.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_1

open IGBlueprint
open IGBlueprint.Lib.N43_1Fin (codeO Pair Basis Conf imW)

theorem critical_twoEnded {K : ℝ} (hK : 8 ≤ K) : (criticalPair K).twoEnded K := by
  have hc : ∀ (s : Side) (r : ℝ), 0 ≤ r → (criticalPair K).cum s r = crit K := by
    intro s r hr
    cases s <;>
      (show (∑ i : Fin 1, if |([((0 : ℝ), crit K)].get i).1| ≤ r then ([((0 : ℝ), crit K)].get i).2 else 0) = crit K
       rw [Fin.sum_univ_one]
       simp [hr])
  have h1 : ∀ (l : List (ℝ × ℝ)), l = [(0, crit K)] → ∀ i : Fin l.length, (l.get i).1 = 0 := by
    rintro l rfl i
    have : i = ⟨0, Nat.one_pos⟩ := Fin.ext (by have h : i.val < 1 := i.2; show i.val = 0; omega)
    rw [this]; rfl
  have hL : ∀ i, (criticalPair K).xL i = 0 := fun i => h1 _ rfl i
  have hR : ∀ i, (criticalPair K).xR i = 0 := fun i => h1 _ rfl i
  refine ⟨⟨?_, fun s r hr => ?_⟩, fun s r hr => ?_⟩
  · exact ⟨fun i j _ => by rw [hL i, hL j], fun i => (hL i).le, fun i j _ => by rw [hR i, hR j],
      fun i => (hR i).ge⟩
  · rw [hc s r hr]; unfold crit; linarith
  · rw [hc s r hr]; unfold crit avoid; linarith

/-- The affine maps of the half plane. -/
theorem conf_aff {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c) {F G : ℂ → ℂ} (hF : ∀ w, F w = (a : ℂ) * w + (b : ℂ))
    (hG : ∀ w, G w = (c : ℂ) * w + (d : ℂ)) (h1 : ∀ w, G (F w) = w) (h2 : ∀ w, F (G w) = w) :
    Conf hWin hWin F G (fun _ => 0) := by
  have e : F = fun w => (a : ℂ) * w + (b : ℂ) := funext hF
  have mF : MapsTo F H H := fun w hw => by
    show 0 < (F w).im
    rw [hF]; simpa using mul_pos ha hw
  have mG : MapsTo G H H := fun w hw => by
    show 0 < (G w).im
    rw [hG]; simpa using mul_pos hc hw
  refine ⟨N43_1Fin.half_sc, N43_1Fin.half_sc, ?_, ⟨mF, ?_, fun w hw => ⟨G w, mG hw, h2 w⟩⟩,
    ⟨fun w _ => h1 w, fun w _ => h2 w⟩, continuousOn_const, fun w _ => ?_⟩
  · rw [e]; exact ((differentiable_id.const_mul _).add_const _).differentiableOn
  · intro x _ y _ h
    rw [← h1 x, ← h1 y, h]
  · have hd : deriv F w = (a : ℂ) := by
      rw [e]; exact (((hasDerivAt_id w).const_mul (a : ℂ)).add_const (b : ℂ)).deriv.trans (mul_one _)
    rw [hd]
    refine ⟨by exact_mod_cast ha.ne', ?_⟩
    simp [cis, abs_of_pos ha]

theorem atInfinity_cont {F G : ℂ → ℂ} (hF : Continuous F) (hG : Continuous G) (h1 : ∀ w, G (F w) = w)
    (h2 : ∀ w, F (G w) = w) : Continuous (atInfinity F) := by
  let e : ℂ ≃ₜ ℂ := Homeomorph.mk ⟨F, G, h1, h2⟩ hF hG
  have he : atInfinity F = e.onePointCongr := funext fun x => by
    induction x using OnePoint.rec <;> rfl
  rw [he]; exact e.onePointCongr.continuous

theorem atInfinity_cancel {F G : ℂ → ℂ} (h : ∀ w, F (G w) = w) (A : Set Sph) :
    atInfinity F '' (atInfinity G '' A) = A := by
  have e : ∀ x : Sph, atInfinity F (atInfinity G x) = x := fun x => by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe w => exact congrArg pt (h w)
  rw [image_image]
  simp only [e, image_id']

/-- **T3**: the chart codes of the two sides lie on the two arms of the matching pair. -/
theorem chart_codes_arm (K : ℝ) (hK : 8 ≤ K) (z : ℂ) (hz : z ∈ H) (U : ℕ → Window × Window)
    (hU : ∀ j, Pair H (U j) ∧ Complex.I ∈ points (U j).1) :
    ∀ᵐ g ∂(criticalPair K).field K, ∀ (s : Side) (j : ℕ),
      (chartCode K s z (U j).1 (U j).2 g).trace ⊆ (armPath K s z g).trace := by
  set w := criticalPair K
  have hk := (N43_3Fin.dual_flowing hK).1
  have hk' : dual K ≤ 8 / 3 := by have := (N43_3Fin.dual_flowing hK).2; linarith
  have hb := N43_3Fin.steps_valid K w
  have hw : w.twoEnded K := critical_twoEnded hK
  have ha : 0 < z.im := hz
  -- the affine map and its inverse
  set f : ℂ → ℂ := affH z with hfdef
  set g : ℂ → ℂ := fun v => ((z.im⁻¹ : ℝ) : ℂ) * v + ((-(z.re * z.im⁻¹) : ℝ) : ℂ) with hgdef
  have hf : ∀ v, f v = (z.im : ℂ) * v + (z.re : ℂ) := fun v => rfl
  have hg : ∀ v, g v = ((z.im⁻¹ : ℝ) : ℂ) * v + ((-(z.re * z.im⁻¹) : ℝ) : ℂ) := fun v => rfl
  have hne : (z.im : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have gf : ∀ v, g (f v) = v := fun v => by rw [hg, hf]; push_cast; field_simp; ring
  have fg : ∀ v, f (g v) = v := fun v => by rw [hg, hf]; push_cast; field_simp; ring
  have Cf : Conf hWin hWin f g (fun _ => 0) := conf_aff ha (inv_pos.2 ha) hf hg gf fg
  have Cg : Conf hWin hWin g f (fun _ => 0) := conf_aff (inv_pos.2 ha) ha hg hf fg gf
  have cf : Continuous (atInfinity f) := atInfinity_cont
    (((continuous_const.mul continuous_id).add continuous_const)) 
    (((continuous_const.mul continuous_id).add continuous_const)) gf fg
  have cg : Continuous (atInfinity g) := atInfinity_cont
    (((continuous_const.mul continuous_id).add continuous_const))
    (((continuous_const.mul continuous_id).add continuous_const)) fg gf
  have hfI : f Complex.I = z := by rw [hf, add_comm]; exact Complex.re_add_im z
  have hgz : g z = Complex.I := by rw [← hfI, gf]
  -- the windows
  have h21 : ∀ j, points (U j).1 ⊆ points (U j).2 := fun j =>
    subset_closure.trans (hU j).1.ins.2 |>.trans' subset_rfl
  have h2H : ∀ j, points (U j).2 ⊆ H := fun j => subset_closure.trans (hU j).1.sub
  have h1H : ∀ j, points (U j).1 ⊆ H := fun j => (h21 j).trans (h2H j)
  have pim : ∀ (W : Window), points W ⊆ H → points (imW f W) = f '' points W := fun W hW =>
    Cf.homeo.points_imW hW
  let e : ℂ ≃ₜ ℂ := Homeomorph.mk ⟨f, g, gf, fg⟩ ((continuous_const.mul continuous_id).add continuous_const)
    ((continuous_const.mul continuous_id).add continuous_const)
  have ecl : ∀ A : Set ℂ, closure (f '' A) = f '' closure A := fun A => (e.image_closure A).symm
  set w' : ℕ → Window × Window := fun j => (imW f (U j).1, imW f (U j).2)
  have hp : ∀ j, Pair (points hWin) (w' j) := by
    intro j
    have hcl1 : IsCompact (closure (points (U j).1)) := (hU j).1.ins.1
    have hcl2 : closure (points (U j).2) ⊆ H := (hU j).1.sub
    refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only [w']
    · rw [pim _ (h1H j)]; exact (hU j).1.c1.image _ e.continuous.continuousOn
    · rw [pim _ (h2H j)]; exact (hU j).1.c2.image _ e.continuous.continuousOn
    · rw [pim _ (h1H j), ecl]; exact hcl1.image e.continuous
    · rw [pim _ (h1H j), pim _ (h2H j), ecl]; exact image_mono (hU j).1.ins.2
    · rw [pim _ (h2H j), ecl]; exact (hU j).1.cpt.image e.continuous
    · rw [pim _ (h2H j), ecl]
      rintro _ ⟨v, hv, rfl⟩
      exact Cf.bij.mapsTo (hcl2 hv)
  have hmem : ∀ j, z ∈ points (w' j).1 := fun j => by
    show z ∈ points (imW f (U j).1)
    rw [pim _ (h1H j)]; exact ⟨_, (hU j).2, hfI⟩
  have hF : ∃ F, PlaneVersion (.flow (dual K) 0 0) F := N43_1Fin.version_of N43_2Fin.frozen28_3 hk
  have hm := (N25_6Fin.mean_spec hb).1
  -- the facts of the half rays
  have reads : ∀ᵐ h ∂(w.unsigned K).law, ∀ (s : Side) (j : ℕ), N43_1Fin.Reads hWin z
      (halfRay (dual K) s.θ (w.unsigned K) z h) (w' j).1 (codeO (.flow (dual K) 0 0) z (s.θ * chi (dual K)) (w' j).1 (w' j).2
        (restrictField (w' j).2 h)) := by
    have h1 : ∀ s : Side, ∀ᵐ h ∂(w.unsigned K).law, ∀ j : ℕ, N43_1Fin.Reads hWin z
        (halfRay (dual K) s.θ (w.unsigned K) z h) (w' j).1 (codeO (.flow (dual K) 0 0) z (s.θ * chi (dual K)) (w' j).1
          (w' j).2 (restrictField (w' j).2 h)) := fun s => by
      filter_upwards [N43_4Fin.ae_reads (θ := s.θ) hk hb hz hp] with h h1 j using h1 j (hmem j)
    filter_upwards [h1 .left, h1 .right] with h a b s
    cases s
    exacts [a, b]
  have rep : ∀ᵐ h ∂(w.unsigned K).law, ∀ (s : Side) (n : ℕ),
      (Ray.geometry hWin z (halfRay (dual K) s.θ (w.unsigned K) z h) n).Prefix (halfPath (dual K) s.θ (w.unsigned K) z h) := by
    filter_upwards [N43_4Fin.ae_rep (θ := Side.θ .left) hk hk' hb hz,
      N43_4Fin.ae_rep (θ := Side.θ .right) hk hk' hb hz] with h a b s
    cases s
    exacts [a.2, b.2]
  have rg : ∀ᵐ h ∂(w.unsigned K).law, ∀ s : Side,
      N25_1Fin.Rg (.flow (dual K) 0 0) (around hWin z) (halfRay (dual K) s.θ (w.unsigned K) z h) := by
    have h1 : ∀ s : Side, ∀ᵐ h ∂(w.unsigned K).law,
        N25_1Fin.Rg (.flow (dual K) 0 0) (around hWin z) (halfRay (dual K) s.θ (w.unsigned K) z h) := fun s =>
      N43_1Fin.ae_rg_one (N26_1Fin.flow_good (dual K) hk) (N43_1Fin.half_fits hb) (N43_2Fin.version (θ := s.θ) hk hb hz).2
    filter_upwards [h1 .left, h1 .right] with h a b s
    cases s
    exacts [a, b]
  have loc : ∀ᵐ h ∂(w.unsigned K).law, ∀ (s : Side) (j : ℕ),
      (chartCode K s z (U j).1 (U j).2 (-h)).trace ⊆
        (codeO (.flow (dual K) 0 0) z (s.θ * chi (dual K)) (w' j).1 (w' j).2 (restrictField (w' j).2 h)).trace := by
    have h1 : ∀ (s : Side) (j : ℕ), ∀ᵐ h ∂(w.unsigned K).law,
        (chartCode K s z (U j).1 (U j).2 (-h)).trace ⊆
          (codeO (.flow (dual K) 0 0) z (s.θ * chi (dual K)) (w' j).1 (w' j).2 (restrictField (w' j).2 h)).trace := by
      intro s j
      have hc := N43_1Fin.code_loc hk hF Cg N43_1Fin.half_greenian.1 le_rfl hm (s.θ * chi (dual K)) (hp j) (hmem j)
      filter_upwards [hc] with h h2
      have hO : points (w' j).2 ⊆ H := subset_closure.trans (hp j).sub
      have hcond : restrictField (w' j).2 h =
          pullAdd (w' j).2 g (fun _ => -chi (dual K) * 0) (pullAdd hWin f (fun _ => 0) h) := by
        rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := (w' j).2) (f := f) (g := g) (a := fun _ => 0)
          (b := fun _ => -chi (dual K) * 0) Cf.fd (fun x _ y _ h => by rw [← gf x, ← gf y, h]) Cf.bij.mapsTo
          continuousOn_const (Cg.fd.mono hO) (fun x _ y _ h => by rw [← fg x, ← fg y, h]) (Cg.bij.mapsTo.mono_left hO)
          continuousOn_const h, ← N27_3Fin.pullAdd_self hO]
        congr 1
        · funext v; exact (fg v).symm
        · funext v; simp
      have h3 := h2 hWin (pullAdd hWin f (fun _ => 0) h) le_rfl hcond
      have e1 : imW g (w' j).1 = (U j).1 := Cg.imW_imW (h1H j)
      have e2 : imW g (w' j).2 = (U j).2 := Cg.imW_imW (h2H j)
      rw [hgz, e1, e2] at h3
      have e3 : chartCode K s z (U j).1 (U j).2 (-h) =
          (codeO (.flow (dual K) 0 0) Complex.I (s.θ * chi (dual K)) (U j).1 (U j).2
            (restrictField (U j).2 (pullAdd hWin f (fun _ => 0) h))).map (atInfinity f) := by
        unfold chartCode
        rw [neg_neg]
      rw [e3, ← h3, IGBlueprint.Lib.N7_1C.trace_map _ cf, IGBlueprint.Lib.N7_1C.trace_map _ cg, atInfinity_cancel fg]
    have h2 := fun s => ae_all_iff.2 (h1 s)
    filter_upwards [h2 .left, h2 .right] with h a b s j
    cases s
    exacts [a j, b j]
  -- the first part of the arm
  have h25 := @IGBlueprint.n25_6
  have h27 := @IGBlueprint.n27_6
  have hG : N43_3Fin.GapStep := N43_3Fin.gapStep h27
  have hP : N43_3Fin.PositiveStep := N43_3Fin.positiveStep h25 (N43_3Fin.restartStep_of h25 hG N43_3Fin.Rst.valueStep)
  obtain ⟨f0, a0, b0, hf0⟩ := N43_3Fin.exists_strip
  have arm : ∀ᵐ h ∂(w.unsigned K).law, ∀ s : Side,
      (halfPath (dual K) s.θ (w.unsigned K) z h).trace ⊆ (armPath K s z (-h)).trace := by
    filter_upwards [N43_3Fin.ae_reg (N43_3Fin.frozen43_2 h25) (N43_3Fin.vertexStep h25) N43_3Fin.innerStep hG hK hw hz ∅ hf0,
      N43_3Fin.ae_rays N43_3Fin.mirrorStep N43_3Fin.exchangeStep hK hw hz,
      N43_3Fin.ae_second hP hK hw hz (N43_3Fin.sat ∅)] with h hR hY h2 s
    have earm : armPath K s z (-h) = (N43_3Fin.arm N43_3Fin.flip (N43_3Fin.inp K w z h) s).path := by
      have e0 : atLabel K w z (-h) = N43_3Fin.inp K w z h := by
        show (⟨K, w, z, - -h⟩ : ArmInput) = ⟨K, w, z, h⟩
        rw [neg_neg]
      cases s <;>
        (show ((atLabel K w z (-h)).arm _).path = _
         rw [e0]; rfl)
    have einit : halfPath (dual K) s.θ (w.unsigned K) z h = (N43_3Fin.inp K w z h).initial s := rfl
    rw [earm, einit]
    by_cases hs : (N43_3Fin.inp K w z h).land s ∈ s.ray
    · have : (N43_3Fin.arm N43_3Fin.flip (N43_3Fin.inp K w z h) s).path = (N43_3Fin.inp K w z h).initial s := by
        unfold N43_3Fin.arm
        simp only [if_pos hs]
      rw [this]
    · have hs' : (N43_3Fin.inp K w z h).land s ∈ s.opp.ray := (hR.side s).resolve_left hs
      obtain ⟨r, τ, hL⟩ := N43_3Fin.exists_launch hR.ends.1.1 hY s
      have hS := h2 s (hR.launch_wrong hL hY hs')
      have hj : ((N43_3Fin.inp K w z h).initial s).finish =
          (((N43_3Fin.launch N43_3Fin.flip (N43_3Fin.inp K w z h) s).slit.tail
            (N43_3Fin.launch N43_3Fin.flip (N43_3Fin.inp K w z h) s)).map
              (N43_3Fin.restore N43_3Fin.flip (N43_3Fin.inp K w z h) s)).start := by
        rw [← hL.first, hL.sym.finish, hL.sym.start, hS.start]
      rw [N43_3Fin.Reg.arm_wrong hs']
      dsimp only
      rw [IGBlueprint.Lib.N7_3Fin.trace_join hj]
      exact subset_union_left
  have key : ∀ᵐ h ∂(w.unsigned K).law, ∀ (s : Side) (j : ℕ),
      (chartCode K s z (U j).1 (U j).2 (-h)).trace ⊆ (armPath K s z (-h)).trace := by
    filter_upwards [reads, rep, rg, loc, arm] with h h1 h2 h3 h4 h5 s j
    obtain ⟨n, hn⟩ := (h1 s j).geometry (h3 s)
    refine (h4 s j).trans (Subset.trans ?_ (h5 s))
    exact (IGBlueprint.Lib.N2_3.trace_prefix hn).trans (IGBlueprint.Lib.N2_3.trace_prefix (h2 s n))
  rw [← N43_3Fin.field_unsigned] at key
  filter_upwards [ae_of_ae_map IGBlueprint.Lib.N7_1F.measurable_neg_fld.aemeasurable key] with g0 hg0 s j
  have := hg0 s j
  rwa [neg_neg] at this

end IGBlueprint.Lib.N46_1
