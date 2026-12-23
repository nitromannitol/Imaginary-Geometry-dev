import IGBlueprint.Lib.N34_4LogTransfer
import IGBlueprint.Lib.N34_4AllContacts
import IGBlueprint.Lib.N34_4Gauge
import IGBlueprint.Lib.N34_4RoomExitReduce
import IGBlueprint.Lib.N29_11Towers
import IGBlueprint.Lib.N24_5RayCore

/-! Node 34.4: one lift about `z` of the ray from `w` obeys the meeting rule with both walls of a
room. The walls are sheets of the two rays from `z`, shifted by one ground index. The shift is
taken up by the offset of the lift. IG.tex, lem:cellblock. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N28_4 IGBlueprint.Lib.N24_5Ray IGBlueprint.Lib.N29_11
  IGBlueprint.Lib.N29_1

local notation "I" => unitInterval

/-- The passage with its offset moved by `d`. -/
private def moved (a : Passage) (d : ℝ) : Passage := ⟨a.I, a.pos, a.arg, a.offset + d⟩

private theorem tame_moved {a : Passage} (ha : Tame a) (d : ℝ) : Tame (moved a d) :=
  ⟨ha.all, ha.cont, ha.arcs, ha.proper⟩

/-- Moving both offsets by the same amount keeps the rule. -/
private theorem rules_moved {k d s t : ℝ} {a b : Passage} (ha : Tame a) (hb : Tame b)
    (h : RuleClauses k a b s t) : RuleClauses k (moved a d) (moved b d) s t := by
  have tw : ∀ (c : Passage) (r : ℝ), Twin (moved c d) c r 0 (OrderIso.refl ℝ) := fun c r =>
    ⟨Eventually.of_forall fun _ => rfl, Eventually.of_forall fun q _ => by
      change c.arg q.1 q.2 = c.arg q.1 q.2 + fullTurn * ((0 : ℤ) : ℝ)
      rw [Int.cast_zero, mul_zero, add_zero]⟩
  refine meet_twin (tame_moved ha d) (tame_moved hb d) ha hb (tw a s) (tw b t) ?_ h.1 h.2
  change b.offset + d - (a.offset + d) = b.offset - a.offset + (((0 : ℤ) - 0 : ℤ) : ℝ) * period k
  push_cast; ring

private theorem tame_log {γ : Ray} (hγ : Lines γ) (p : Seed) (θ : ℝ) (j : ℤ) :
    Tame (Passage.logLine ⊤ γ p θ j) := by
  have hI : (Passage.logLine ⊤ γ p θ j).I = univ := eq_univ_of_forall hγ.1
  have hl : ProperLine (Passage.logLine ⊤ γ p θ j).pos := hγ.2 j
  have harg : (Passage.logLine ⊤ γ p θ j).arg =
      logSecants univ (Passage.logLine ⊤ γ p θ j).pos := by
    rw [← hI]; rfl
  refine ⟨hI, hl.cont, fun s => ?_, ?_⟩
  · have h := (logSecants_spec hl).1
    rw [← harg] at h
    have sub : secantDomain (Icc (s - 1) (s + 1)) ⊆ secantDomain univ :=
      fun q hq => ⟨mem_univ _, mem_univ _, hq.2.2⟩
    exact ⟨1, one_pos, hI ▸ subset_univ _, hl.cont.continuousOn, hl.inj.injOn,
      h.1.mono sub, fun q hq => h.2 q (sub hq)⟩
  · exact tendsto_atTop_mono (fun t => Complex.re_le_norm _) hl.hi

private theorem tame_log_project {γ : Ray} (hγ : Lines γ) (p : Seed) (θ : ℝ) (j : ℤ) (z : ℂ) :
    Tame ((Passage.logLine ⊤ γ p θ j).project z) := by
  have hI : (Passage.logLine ⊤ γ p θ j).I = univ := eq_univ_of_forall hγ.1
  have hl : ProperLine (Passage.logLine ⊤ γ p θ j).pos := hγ.2 j
  refine ⟨hI, (Complex.continuous_exp.comp hl.cont).add continuous_const,
    fun s => project_localArc_of_logSecants hI hl rfl z s, ?_⟩
  have h1 : Tendsto (fun t => Real.exp (((Passage.logLine ⊤ γ p θ j).pos t).re) + -‖z‖)
      atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Real.tendsto_exp_atTop.comp hl.hi)
  refine tendsto_atTop_mono (fun t => ?_) h1
  change _ ≤ ‖Complex.exp ((Passage.logLine ⊤ γ p θ j).pos t) + z‖
  rw [← Complex.norm_exp]
  have := norm_sub_norm_le (Complex.exp ((Passage.logLine ⊤ γ p θ j).pos t)) (-z)
  rwa [norm_neg, sub_neg_eq_add, sub_eq_add_neg] at this

/-- The sheet `j` of the shifted ray is the sheet `j + c` of the ray, with its offset moved. -/
private theorem log_addIndex {γ : Ray} (hγ : Lines γ) (p : Seed) (θ : ℝ) (j c : ℤ) :
    Passage.logLine ⊤ (γ.addIndex c) p θ j =
      moved (Passage.logLine ⊤ γ p θ (j + c)) (c * p.r) := by
  have hv : deck j ∘ Ray.logPath ⊤ (γ.addIndex c) = deck (j + c) ∘ Ray.logPath ⊤ γ := by
    funext t
    exact congrFun (lifts_addIndex γ c j) t
  have hI : {t | Ray.live ⊤ (γ.addIndex c) t} = {t | Ray.live ⊤ γ t} := by
    exact (eq_univ_of_forall (hγ.addIndex c).1).trans (eq_univ_of_forall hγ.1).symm
  unfold Passage.logLine moved
  dsimp only
  rw [hv, hI]
  congr 1
  push_cast; ring

/-- The lift about `z` of a tame passage which misses `z` is tame. -/
private theorem tame_lift {a : Passage} (ha : Tame a) {z : ℂ} {α : ℝ → ℂ} (hα : Continuous α)
    (he : ∀ t, Complex.exp (α t) + z = a.pos t) (o : ℝ) :
    Tame ⟨univ, α, fun s t => a.arg s t - expTurn (α s) (α t), o⟩ := by
  refine ⟨rfl, hα, fun s => ?_, ?_⟩
  · obtain ⟨d, hd, _, _, hi, hc, harg⟩ := ha.arcs s
    obtain ⟨e, he0, hsm⟩ := Metric.continuousAt_iff.1 (hα.continuousAt (x := s)) (1 / 4)
      (by norm_num)
    set δ : ℝ := min d (e / 2) with hδ
    have hδ0 : 0 < δ := lt_min hd (by linarith)
    have hsub : Icc (s - δ) (s + δ) ⊆ Icc (s - d) (s + d) := by
      have := min_le_left d (e / 2)
      exact Icc_subset_Icc (by linarith) (by linarith)
    have hball : ∀ t ∈ Icc (s - δ) (s + δ), α t ∈ ball (α s) (1 / 4) := by
      intro t ht
      refine hsm ?_
      have := min_le_right d (e / 2)
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hinj : InjOn α (Icc (s - δ) (s + δ)) := fun x hx y hy h =>
      hi (hsub hx) (hsub hy) (by rw [← he x, ← he y, h])
    have hsd : secantDomain (Icc (s - δ) (s + δ)) ⊆ secantDomain (Icc (s - d) (s + d)) :=
      fun q hq => ⟨hsub hq.1, hsub hq.2.1, hq.2.2⟩
    have hf := chart_exp z (α s)
    have hne : ∀ q ∈ secantDomain (Icc (s - δ) (s + δ)), α q.1 ≠ α q.2 :=
      fun q hq h => (ne_of_lt hq.2.2) (hinj hq.1 hq.2.1 h)
    refine ⟨δ, hδ0, subset_univ _, hα.continuousOn, hinj, ?_, fun q hq => ?_⟩
    · refine (hc.mono hsd).sub ?_
      have h1 : ContinuousOn (fun q : ℝ × ℝ => (α q.1, α q.2))
          (secantDomain (Icc (s - δ) (s + δ))) :=
        ((hα.comp continuous_fst).prodMk (hα.comp continuous_snd)).continuousOn
      have h2 : MapsTo (fun q : ℝ × ℝ => (α q.1, α q.2)) (secantDomain (Icc (s - δ) (s + δ)))
          {w : ℂ × ℂ | w.1 ∈ ball (α s) (1 / 4) ∧ w.2 ∈ ball (α s) (1 / 4) ∧ w.1 ≠ w.2} :=
        fun q hq => ⟨hball _ hq.1, hball _ hq.2.1, hne q hq⟩
      exact ContinuousOn.comp hf.lift.1 h1 h2
    · have k1 := harg q (hsd hq)
      obtain ⟨k2, _⟩ := hf.lift.2 _ (hball _ hq.1) _ (hball _ hq.2.1) (hne q hq)
      have k3 := N27_1.Q025.argOf_mul k1 (N27_3.argOf_inv k2)
      have h0 : a.pos q.2 - a.pos q.1 ≠ 0 := k1.1
      have e1 : (Complex.exp (α q.2) + z) - (Complex.exp (α q.1) + z) =
          a.pos q.2 - a.pos q.1 := by rw [he, he]
      dsimp only at k3
      rw [e1, inv_div, mul_div_cancel₀ _ h0, ← sub_eq_add_neg] at k3
      exact k3
  · have h1 : Tendsto (fun t => (α t).re) atTop atTop := by
      refine Real.tendsto_exp_comp_atTop.1 ?_
      refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (-‖z‖) ha.proper)
      rw [← Complex.norm_exp, ← he t]
      have := norm_add_le (Complex.exp (α t)) z
      linarith
    exact tendsto_atTop_mono (fun t => Complex.re_le_norm _) h1

variable {Ω : Type} [MeasurableSpace Ω]

/-- **One lift of the ray from `w` obeys the rule with both walls.** The hypothesis `hEM` is the
rule in the plane for the meetings of one ray from `w` with two rays from `z`. -/
theorem one_lift_of (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hEM : ∀ (k θ θ' φ : ℝ) (_ : flowing k) (b : Background) (_ : b.U = ⊤)
      (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Fld b.U)
      (_ : b.fits (.flow k 0 0)) (_ : HasLawOn P h b.law) (z w : ℂ) (X X' Y : Ω → Ray)
      (_ : RaySample b (.flow k 0 0) P z θ h X) (_ : RaySample b (.flow k 0 0) P z θ' h X')
      (_ : RaySample b (.flow k 0 0) P w φ h Y),
      ∀ᵐ x ∂P, ∀ s, Ray.live (around b.U w) (Y x) s →
        (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ 0).pos s ≠ z →
        (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ 0).pos s ≠ w →
        ∃ m : ℤ,
          (∀ t, Ray.live (around b.U z) (X x) t →
            (Passage.fromRay b.U z (X x) (.flow k 0 0) θ 0).pos t =
              (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ 0).pos s →
            ∀ n : ℤ, RuleClauses k (Passage.fromRay b.U z (X x) (.flow k 0 0) θ n)
              (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ m) t s) ∧
          (∀ t, Ray.live (around b.U z) (X' x) t →
            (Passage.fromRay b.U z (X' x) (.flow k 0 0) θ' 0).pos t =
              (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ 0).pos s →
            ∀ n : ℤ, RuleClauses k (Passage.fromRay b.U z (X' x) (.flow k 0 0) θ' n)
              (Passage.fromRay b.U w (Y x) (.flow k 0 0) φ m) t s))
    (hk : 8/3 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (θ : ℝ) (hθ : θ = π/2 ∨ θ = -π/2) (w : ℂ) (hwz : w ≠ z) (Lθ : Ω → Ray)
    (hLθ : ordinarySample P (.plane (period k)) k w θ h Lθ) :
    ∀ᵐ x ∂P, ∀ (e : Side) (m : Lens), ∀ s ∈ Icc (0:ℝ) 1, ∀ l : ℝ → ℂ, ContinuousOn l (Icc 0 s) →
      (∀ r ∈ Icc 0 s, l r ∈ closure (points m.dom) ∧
        (planeBranch w (Lθ x)).run r = pt (z + Complex.exp (l r))) →
      ∀ g : ℝ → Sph, (∀ u, g (sig u) = pt ((Passage.ray ⊤ w (Lθ x) k θ).pos u)) →
      ∀ φ : I ≃o I, (∀ t : I, (planeBranch w (Lθ x)).run t = g (φ t)) →
      ∀ hs : s ∈ Icc (0:ℝ) 1, ∀ u : ℝ, sig u = φ ⟨s, hs⟩ →
        ∃ A : Passage, Tame A ∧ Tame (incidentPair k (wallData L R x) e).1 ∧
          Tame (incidentPair k (wallData L R x) e).2 ∧
          (∀ t, Complex.exp (A.pos t) + z = (Passage.ray ⊤ w (Lθ x) k θ).pos t) ∧
          A.pos u = l s ∧
          (∃ δ > 0, ∀ t ∈ Icc (u - δ) u, A.pos t ∈ closure (points m.dom)) ∧
          (∃ j : ℤ, A.offset = (ownPassage k (wallData L R x) e θ).offset + j * period k) ∧
          (∀ v, (incidentPair k (wallData L R x) e).1.pos v = l s →
            RuleClauses k (incidentPair k (wallData L R x) e).1 A v u) ∧
          (∀ r, (incidentPair k (wallData L R x) e).2.pos r = l s →
            RuleClauses k (incidentPair k (wallData L R x) e).2 A r u) := by
  have hk0 : flowing k := ⟨by linarith, hu⟩
  obtain ⟨hfit, hh, hY⟩ := hLθ
  obtain ⟨_, _, hL⟩ := hl
  obtain ⟨_, _, hR⟩ := hr
  filter_upwards [hEM k (π/2) (-π/2) θ hk0 (.plane (period k)) rfl P h hfit hh z w L R Lθ hL hR hY,
    ae_two_rays hk0 hfit rfl hp hh hL hR, ae_two_rays hk0 hfit rfl hp hh hY hY,
    lift_path (Ne.symm hwz) hk0 hfit rfl hp hh hY] with x hE hLR hYY hq
  intro e m s hs01 l hlc hl g hgray φ hφ hs u hsu
  have hU : (Background.plane (period k)).U = ⊤ := rfl
  have ha : ∀ v : ℂ, around (⊤ : Window) v = ⊤ := fun v => by
    unfold around
    exact ite_eq_left rfl
  simp only [hU] at hE
  set p := Seed.flow k 0 0 with hpdef
  have hpr : p.r = period k := flow_r_period hk0.1
  -- the point of the meeting
  have hrun : (planeBranch w (Lθ x)).run s = pt ((Passage.ray ⊤ w (Lθ x) k θ).pos u) := by
    have h1 := hφ ⟨s, hs⟩
    rw [← hsu, hgray] at h1
    exact h1
  have hpos : (Passage.ray ⊤ w (Lθ x) k θ).pos u = z + Complex.exp (l s) := by
    have h1 := (hl s ⟨hs.1, le_rfl⟩).2
    rw [hrun] at h1
    exact OnePoint.coe_injective h1
  obtain ⟨q, hqc, hqe⟩ := hq
  obtain ⟨j0, hj0⟩ : ∃ j0 : ℤ, l s = q u + j0 * (2 * π * Complex.I) := by
    refine Complex.exp_eq_exp_iff_exists_int.1 ?_
    have h1 := hqe u
    rw [hpos, add_comm z] at h1
    exact (add_right_cancel h1).symm
  set α : ℝ → ℂ := fun t => q t + j0 * (2 * π * Complex.I) with hα
  have hαc : Continuous α := hqc.add continuous_const
  have hαe : ∀ t, Complex.exp (α t) + z = (Passage.ray ⊤ w (Lθ x) k θ).pos t := by
    intro t
    rw [← hqe t, hα]
    dsimp only
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hαu : α u = l s := by rw [hj0]
  -- the plane passage of the ray from `w`
  have hliveY : ∀ t, Ray.live (around ⊤ w) (Lθ x) t := fun t => by
    rw [ha]; exact hYY.1.1 t
  have hz : (Passage.fromRay ⊤ w (Lθ x) p θ 0).pos u ≠ z := by
    intro h0
    change (Passage.ray ⊤ w (Lθ x) k θ).pos u = z at h0
    rw [hpos] at h0
    exact Complex.exp_ne_zero _ (add_eq_left.1 h0)
  have hw' : (Passage.fromRay ⊤ w (Lθ x) p θ 0).pos u ≠ w :=
    N27_3.ray_ne_seed ⊤ w (Lθ x) k θ u
  obtain ⟨mm, hm1, hm2⟩ := hE u (hliveY u) hz hw'
  set W := Passage.fromRay ⊤ w (Lθ x) p θ mm with hW
  have hW0 : Tame (Passage.fromRay ⊤ w (Lθ x) p θ 0) := tame_of_lines hYY.1 w k θ
  have hWt : Tame W := tame_gauge _ _ _ _ _ mm 0 hW0
  have hWpos : ∀ t, W.pos t = (Passage.ray ⊤ w (Lθ x) k θ).pos t := fun t =>
    (fromRay_twin ⊤ w (Lθ x) p θ mm 0 t).pos.self_of_nhds
  set c : ℤ := (L x).groundIndex with hc
  set A : Passage := ⟨univ, α, fun a b => W.arg a b - expTurn (α a) (α b),
    W.offset + c * period k⟩ with hA
  have hAt : Tame A := tame_lift hWt hαc (fun t => by rw [hWpos]; exact hαe t) _
  have hAp : A.project z = moved W (c * period k) := by
    have h1 : (A.project z).I = (moved W (c * period k)).I := hWt.all.symm
    have h2 : (A.project z).pos = (moved W (c * period k)).pos := by
      funext t
      change Complex.exp (α t) + z = W.pos t
      rw [hWpos]; exact hαe t
    have h3 : (A.project z).arg = (moved W (c * period k)).arg := by
      funext a b
      change W.arg a b - expTurn (α a) (α b) + expTurn (α a) (α b) = W.arg a b
      rw [sub_add_cancel]
    have ext : ∀ a b : Passage, a.I = b.I → a.pos = b.pos → a.arg = b.arg →
        a.offset = b.offset → a = b := by
      rintro ⟨⟩ ⟨⟩ h1 h2 h3 h4
      cases h1; cases h2; cases h3; cases h4; rfl
    exact ext _ _ h1 h2 h3 rfl
  -- one wall
  have key : ∀ (X : Ray) (θ' : ℝ) (j : ℤ), Lines X →
      (∀ t, Ray.live (around ⊤ z) X t →
        (Passage.fromRay ⊤ z X p θ' 0).pos t = (Passage.fromRay ⊤ w (Lθ x) p θ 0).pos u →
        ∀ n : ℤ, RuleClauses k (Passage.fromRay ⊤ z X p θ' n) W t u) →
      Tame (Passage.logLine ⊤ (X.addIndex c) p θ' j) ∧
        ∀ v, (Passage.logLine ⊤ (X.addIndex c) p θ' j).pos v = l s →
          RuleClauses k (Passage.logLine ⊤ (X.addIndex c) p θ' j) A v u := by
    intro X θ' j hX hrule
    have hb : Tame (Passage.logLine ⊤ (X.addIndex c) p θ' j) := tame_log (hX.addIndex c) p θ' j
    refine ⟨hb, fun v hv => ?_⟩
    have hbp : Tame ((Passage.logLine ⊤ (X.addIndex c) p θ' j).project z) :=
      tame_log_project (hX.addIndex c) p θ' j z
    have hFp : Passage.fromRay ⊤ z X p θ' (j + c) =
        (Passage.logLine ⊤ X p θ' (j + c)).project z := by
      unfold Passage.fromRay
      rw [ha]
    have hbF : (Passage.logLine ⊤ (X.addIndex c) p θ' j).project z =
        moved (Passage.fromRay ⊤ z X p θ' (j + c)) (c * period k) := by
      rw [log_addIndex hX, hFp, hpr]
      rfl
    have hF : Tame (Passage.fromRay ⊤ z X p θ' (j + c)) := hFp ▸ tame_log_project hX p θ' (j + c) z
    have hAq : Tame (A.project z) := hAp ▸ tame_moved hWt _
    have hmeet : (Passage.fromRay ⊤ z X p θ' 0).pos v =
        (Passage.fromRay ⊤ w (Lθ x) p θ 0).pos u := by
      have h1 : (Passage.fromRay ⊤ z X p θ' (j + c)).pos v = Complex.exp (l s) + z := by
        have h2 := congrArg (fun a : Passage => a.pos v) hbF
        change Complex.exp ((Passage.logLine ⊤ (X.addIndex c) p θ' j).pos v) + z =
          (Passage.fromRay ⊤ z X p θ' (j + c)).pos v at h2
        rw [← h2, hv]
      have ht : (Passage.fromRay ⊤ z X p θ' 0).pos v =
          (Passage.fromRay ⊤ z X p θ' (j + c)).pos v :=
        ((fromRay_twin ⊤ z X p θ' (j + c) 0 v).pos.self_of_nhds).symm
      rw [ht, h1, add_comm]
      exact hpos.symm
    have hrr := hrule v (by rw [ha]; exact hX.1 v) hmeet (j + c)
    have hrr' : RuleClauses k ((Passage.logLine ⊤ (X.addIndex c) p θ' j).project z)
        (A.project z) v u := by
      rw [hbF, hAp]
      exact rules_moved hF hWt hrr
    exact meet_of_project z hb hAt hbp hAq (hv.trans hαu.symm) hrr'
  have kA : ∀ j : ℤ, _ := fun j => key (L x) (π/2) j hLR.1 hm1
  have kB : ∀ j : ℤ, _ := fun j => key (R x) (-π/2) j hLR.2.1 hm2
  -- the incoming end of the lift
  have hroom : ∃ δ > 0, ∀ t ∈ Icc (u - δ) u, A.pos t ∈ closure (points m.dom) := by
    set r : ℝ → ℝ := fun t => (φ.symm ⟨sig t, sig_mem t⟩ : ℝ) with hr'
    have hrc : Continuous r := continuous_subtype_val.comp (φ.symm.continuous.comp
      ((show Continuous sig by
        unfold sig
        exact Real.continuous_exp.div (continuous_const.add Real.continuous_exp)
          fun t => by positivity).subtype_mk sig_mem))
    have hru : r u = s := by
      have : (⟨sig u, sig_mem u⟩ : I) = φ ⟨s, hs⟩ := Subtype.ext hsu
      simp only [hr', this, OrderIso.symm_apply_apply]
    have hrI : ∀ t ≤ u, r t ∈ Icc 0 s := by
      intro t ht
      refine ⟨(φ.symm _).2.1, ?_⟩
      rw [← hru]
      exact φ.symm.monotone (show (⟨sig t, sig_mem t⟩ : I) ≤ ⟨sig u, sig_mem u⟩ from
        sig_strictMono.monotone ht)
    have hexp : ∀ t ≤ u, Complex.exp (α t) = Complex.exp (l (r t)) := by
      intro t ht
      have h1 := (hl (r t) (hrI t ht)).2
      have h2 := hφ (φ.symm ⟨sig t, sig_mem t⟩)
      rw [OrderIso.apply_symm_apply] at h2
      change (planeBranch w (Lθ x)).run (r t) = g (sig t) at h2
      rw [hgray, h1] at h2
      have h3 := OnePoint.coe_injective h2
      rw [← hαe t, add_comm z] at h3
      exact (add_right_cancel h3).symm
    have htr : Tendsto r (𝓝[≤] u) (𝓝[Icc 0 s] s) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact hru ▸ (hrc.tendsto u).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht using hrI t ht
    have hd : Tendsto (fun t => α t - l (r t)) (𝓝[≤] u) (𝓝 0) := by
      have h1 : Tendsto α (𝓝[≤] u) (𝓝 (l s)) :=
        hαu ▸ (hαc.tendsto u).mono_left nhdsWithin_le_nhds
      have h2 := (hlc s ⟨hs.1, le_rfl⟩).tendsto.comp htr
      simpa using h1.sub h2
    have hev : ∀ᶠ t in 𝓝[≤] u, α t ∈ closure (points m.dom) := by
      filter_upwards [hd.eventually (Metric.ball_mem_nhds (0 : ℂ) one_pos),
        self_mem_nhdsWithin] with t ht htu
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hexp t htu)
      have hn0 : n = 0 := by
        by_contra h0
        rw [dist_zero_right, hn, add_sub_cancel_left] at ht
        have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
          exact_mod_cast Int.one_le_abs h0
        have h2 : ‖(n : ℂ) * (2 * π * Complex.I)‖ = |(n : ℝ)| * (2 * π) := by
          simp [abs_of_pos Real.pi_pos]
        rw [h2] at ht
        nlinarith [Real.pi_gt_three]
      rw [hn, hn0, Int.cast_zero, zero_mul, add_zero]
      exact (hl (r t) (hrI t htu)).1
    obtain ⟨a, ha1, ha2⟩ := mem_nhdsLE_iff_exists_Icc_subset.1 hev
    refine ⟨u - a, sub_pos.2 ha1, fun t ht => ha2 ?_⟩
    rwa [sub_sub_cancel] at ht
  have hoff : ∀ (θ' : ℝ) (j : ℤ), θ' = θ → ∃ i : ℤ, A.offset =
      (Passage.logLine ⊤ ((L x).addIndex c) p θ' j).offset + i * period k := by
    intro θ' j hθ'
    refine ⟨j - mm + c, ?_⟩
    change -θ * p.σ - mm * p.r + c * period k =
      -θ' * p.σ - j * p.r + ((j - mm + c : ℤ) : ℝ) * period k
    rw [hθ', hpr]
    push_cast; ring
  refine ⟨A, hAt, ?_⟩
  have fin : ∀ (b1 b2 : Passage), Tame b1 → Tame b2 →
      (∀ v, b1.pos v = l s → RuleClauses k b1 A v u) →
      (∀ v, b2.pos v = l s → RuleClauses k b2 A v u) →
      (∃ i : ℤ, A.offset = (if θ = π/2 then e.select b1 b2 else e.select b2 b1).offset +
        i * period k) →
      Tame b1 ∧ Tame b2 ∧
        (∀ t, Complex.exp (A.pos t) + z = (Passage.ray ⊤ w (Lθ x) k θ).pos t) ∧
        A.pos u = l s ∧
        (∃ δ > 0, ∀ t ∈ Icc (u - δ) u, A.pos t ∈ closure (points m.dom)) ∧
        (∃ i : ℤ, A.offset = (if θ = π/2 then e.select b1 b2 else e.select b2 b1).offset +
          i * period k) ∧
        (∀ v, b1.pos v = l s → RuleClauses k b1 A v u) ∧
        (∀ v, b2.pos v = l s → RuleClauses k b2 A v u) :=
    fun b1 b2 h1 h2 h3 h4 h5 => ⟨h1, h2, hαe, hαu, hroom, h5, h3, h4⟩
  have hne : (-π/2 : ℝ) ≠ π/2 := by
    intro h0
    linarith [Real.pi_pos]
  have hpair : (incidentPair k (wallData L R x) e) =
      e.select (Passage.logLine ⊤ ((L x).addIndex c) p (π/2) 0,
          Passage.logLine ⊤ ((R x).addIndex c) p (-π/2) 1)
        (Passage.logLine ⊤ ((R x).addIndex c) p (-π/2) 0,
          Passage.logLine ⊤ ((L x).addIndex c) p (π/2) 0) := by
    unfold incidentPair wallData Ray.ground Ray.companion sheets
    rfl
  -- the offsets of the walls do not depend on the ray
  have hsame : ∀ (X Y : Ray) (θ' : ℝ) (j : ℤ),
      (Passage.logLine ⊤ X p θ' j).offset = (Passage.logLine ⊤ Y p θ' j).offset :=
    fun _ _ _ _ => rfl
  unfold ownPassage
  dsimp only
  rw [hpair]
  cases e
  · simp only [Side.select, ite_true]
    refine fin _ _ (kA 0).1 (kB 1).1 (kA 0).2 (kB 1).2 ?_
    rcases hθ with h0 | h0
    · rw [ite_eq_left h0]
      exact hoff (π/2) 0 h0.symm
    · rw [ite_eq_right (h0 ▸ hne)]
      exact hoff (-π/2) 1 h0.symm
  · simp only [Side.select, reduceCtorEq, ite_false]
    refine fin _ _ (kB 0).1 (kA 0).1 (kB 0).2 (kA 0).2 ?_
    rcases hθ with h0 | h0
    · rw [ite_eq_left h0]
      exact hoff (π/2) 0 h0.symm
    · rw [ite_eq_right (h0 ▸ hne)]
      exact hoff (-π/2) 0 h0.symm

end IGBlueprint.Lib.N34_4
