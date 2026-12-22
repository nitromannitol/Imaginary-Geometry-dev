import IGBlueprint.S31WindingData
import IGBlueprint.Lib.N31_6FinArm
import IGBlueprint.Lib.N29_11FinPlane
import IGBlueprint.S27Common
import IGBlueprint.S28Returns
import IGBlueprint.S28Graph
import IGBlueprint.S29Lifts

/-!
# Node 31.6: winding from two opposite-angle joins

`n31_6`: the frozen statement, with no hypotheses. The almost sure input: the contact rules of
equal and of opposite angles (from 27.5 and 28.2), the order of the lifts of one ray (29.2) and
coalescence (28.4). 31.5 is not used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N31_6Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {e : PlaneRay} {v : ℂ}

theorem sheets_pos (he : Nice e) (j m : ℤ) (p : Seed) (θ : ℝ) :
    (sheets p θ (e.addIndex j).sequence m).pos = line e (j + m) :=
  N29_1.logLine_pos (logProps he).toTipProps j m ⊤ rfl p θ

/-- The frozen `attaches` in the notation of this folder. -/
theorem attaches_iff (he : Nice e) (j : ℤ) (p : Seed) (θ : ℝ) (C : Curve) (i : Fin 2) :
    C.attaches v (sheets p θ (e.addIndex j).sequence) i ↔ Attached e v j C i := by
  have h0 : (sheets p θ (e.addIndex j).sequence 0).pos = line e j := by
    rw [sheets_pos he, add_zero]
  have h1 := sheets_pos he j 1 p θ
  have ha : (sheets p θ (e.addIndex j).sequence 0).above = upSet (line e j) := by
    rw [← h0]; rfl
  have hb : (sheets p θ (e.addIndex j).sequence 1).below = downSet (line e (j + 1)) := by
    rw [← h1]; rfl
  unfold Curve.attaches Passage.gapRegion
  rw [ha, hb, sheets_pos he]
  constructor
  · rintro ⟨l, h2, h3, h4, h5⟩
    exact ⟨l, ⟨⟨h2, fun s hs => (h4 s hs).1⟩, h3, fun s hs => (h4 s hs).2⟩, h5⟩
  · rintro ⟨l, hl, h5⟩
    exact ⟨l, hl.lift.cont, hl.gap, fun s hs => ⟨hl.lift.val s hs, hl.strip s hs⟩, h5⟩

theorem apart_pi (θ : ℝ) : Apart θ (θ + π) := by
  intro n hn
  have h1 : (1 : ℝ) = n * 2 := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  have h2 : (1 : ℤ) = n * 2 := by exact_mod_cast h1
  omega

theorem hub_of (he : Nice e) {e' : PlaneRay} {d : ℤ} (h : Alt e e' d)
    (hs : ∀ s t, pos e v s = pos e v t → CR (pos e v) (pos e v) s t) : Hub e v := by
  refine ⟨he, fun m => ?_, hs⟩
  have h1 := (h (m - d)).2
  have h2 := (h (m - d + 1)).1
  rw [show m - d + d = m by ring] at h1
  rw [show m - d + 1 + d = m + 1 by ring] at h2
  exact h1.trans h2

theorem coalesce_least {k θ : ℝ} {z w : ℂ} {f g : PlaneRay} (hf : Nice f) (hg : Nice g) {i j : ℤ}
    (h : coalesce k θ z w (f.addIndex i).sequence (g.addIndex j).sequence) :
    IsLeast ((crv (pos f z) z).tailPairs (crv (pos g w) w))
      ((crv (pos f z) z).merger (crv (pos g w) w)) := by
  have h1 := h.2.2.2.2.2.1
  rwa [hf.limitPath, hg.limitPath] at h1

/-- **Node 31.6.** The frozen statement. -/
theorem n31_6 {ι Ω : Type} [MeasurableSpace Ω] [Countable ι] (k θ : ℝ) (P : Measure Ω) (z : ι → ℂ)
    (h : Ω → PlaneField) (L R : Ω → ι → Ray)
    (hl : planeSamples k θ P z h L) (hr : planeSamples k (θ+π) P z h R) :
    ∀ᵐ x ∂P,
      (∀ i j, z i ≠ z j → ∃! e, attachesTo k θ z (L x) i j e) ∧
      ∀ i j a, z i ≠ z j → z i ≠ z a → z j ≠ z a →
        let e := fun u => port k θ z (L x) u a
        (walkAround z (L x) (R x) i j).winds (z a) (((e i).val : ℤ) - (e j).val) := by
  have h27 : N28_4Fin.Frozen27_5 := @IGBlueprint.n27_5
  have h28 : Frozen28_2 := @IGBlueprint.n28_2
  have h29 : Frozen29_2 := @IGBlueprint.n29_2
  have hk : flowing k := hl.1
  have hl' : SameField (.plane (sd k).r) k P z (fun _ => θ) h L := by rw [sd_r hk]; exact hl
  have hr' : SameField (.plane (sd k).r) k P z (fun _ => θ + π) h R := by rw [sd_r hk]; exact hr
  have cL := ((IGBlueprint.n28_4 k θ (.plane (sd k).r) P z h L hl').2 rfl).1
  have cR := ((IGBlueprint.n28_4 k (θ + π) (.plane (sd k).r) P z h R hr').2 rfl).1
  obtain ⟨-, -, hP, hh, sL⟩ := hl'
  obtain ⟨-, -, -, -, sR⟩ := hr'
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 h27 h28 hk
  have hne : ∀ φ : ℝ, ∀ᵐ g ∂plaw (sd k), ∀ i j, z i ≠ z j → ∀ s, ln F φ (z i) g s ≠ z j := fun φ => by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : z i = z j
    · exact .of_forall fun g hg => absurd hij hg
    · exact (ae_ne hk hF φ hij).mono fun g hg _ => hg
  have key : ∀ᵐ g ∂plaw (sd k), (∀ i, Nice (ray F θ (z i) g)) ∧ (∀ i, Nice (ray F (θ + π) (z i) g)) ∧
      (∀ a, Hub (ray F θ (z a) g) (z a)) ∧
      (∀ i a, z i ≠ z a → Arm (ray F θ (z a) g) (z a) (ln F θ (z i) g) (z i)) ∧
      ∀ i a, z i ≠ z a → Arm (ray F θ (z a) g) (z a) (ln F (θ + π) (z i) g) (z i) ∧
        NoRun (ray F θ (z a) g) (z a) (ln F (θ + π) (z i) g) := by
    filter_upwards [ae_all_iff.2 fun i => ae_ray hk hF θ (z i),
      ae_all_iff.2 fun i => ae_ray hk hF (θ + π) (z i),
      ae_all_iff.2 fun a => ae_alt h29 hk hF (apart_pi θ) (z a),
      ae_all_iff.2 fun a => ae_all_iff.2 fun i => ae_contact h27 h28 hk hG hF θ (z a) (z i),
      ae_all_iff.2 fun a => ae_all_iff.2 fun i => ae_nr h27 h28 hk hF (apart_pi θ) (z a) (z i),
      hne θ, hne (θ + π)] with g g1 g2 g3 g4 g5 g6 g7
    refine ⟨g1, g2, fun a => ?_, fun i a hia => ?_, fun i a hia => ⟨?_, ?_⟩⟩
    · obtain ⟨d, hd⟩ := g3 a
      exact hub_of (g1 a) hd fun s t hst => (g4 a a s t hst).1
    · exact arm_of_cr (g1 a) ((g1 i).ridge _) (g6 i a hia) hia (g6 a i hia.symm)
        fun s t hst => (g4 a i s t hst).1
    · exact arm_of_nr hk (g1 a) ((g2 i).ridge _) (g7 i a hia) hia (g6 a i hia.symm) (g5 a i)
    · exact noRun_of_nr (g1 a) ((g2 i).ridge _) (g5 a i)
  have hh' : P.map h = plaw (sd k) := hh.2
  rw [← hh'] at key
  filter_upwards [ae_of_ae_map hh.1 key, cL, cR, ae_all_iff.2 fun i => sample_ray hk hF hh (sL i),
    ae_all_iff.2 fun i => sample_ray hk hF hh (sR i)] with x ⟨n1, n2, hH, hA, hB⟩ cL cR eL eR
  choose J hJ using eL
  choose J' hJ' using eR
  -- the branches are the directed curves of the paths
  have bL : ∀ i, branches z (L x) i = crv (ln F θ (z i) (h x)) (z i) := fun i => by
    unfold branches planeBranch
    rw [hJ i]; exact (n1 i).limitPath _ _
  have bR : ∀ i, branches z (R x) i = crv (ln F (θ + π) (z i) (h x)) (z i) := fun i => by
    unfold branches planeBranch
    rw [hJ' i]; exact (n2 i).limitPath _ _
  have hatt : ∀ i a q, attachesTo k θ z (L x) i a q ↔ Attached (ray F θ (z a) (h x)) (z a) (J a)
      (crv (ln F θ (z i) (h x)) (z i)) q := fun i a q => by
    unfold attachesTo
    rw [bL, hJ a]
    exact attaches_iff (n1 a) _ _ _ _ _
  have lL : ∀ i j, z i ≠ z j → IsLeast ((crv (ln F θ (z i) (h x)) (z i)).tailPairs
      (crv (ln F θ (z j) (h x)) (z j))) ((crv (ln F θ (z i) (h x)) (z i)).merger
        (crv (ln F θ (z j) (h x)) (z j))) := fun i j hij => by
    have h1 := cL i j hij
    rw [hJ i, hJ j] at h1
    exact coalesce_least (n1 i) (n1 j) h1
  have lR : ∀ i j, z i ≠ z j → IsLeast ((crv (ln F (θ + π) (z i) (h x)) (z i)).tailPairs
      (crv (ln F (θ + π) (z j) (h x)) (z j))) ((crv (ln F (θ + π) (z i) (h x)) (z i)).merger
        (crv (ln F (θ + π) (z j) (h x)) (z j))) := fun i j hij => by
    have h1 := cR i j hij
    rw [hJ' i, hJ' j] at h1
    exact coalesce_least (n2 i) (n2 j) h1
  have one : ∀ i j, z i ≠ z j → ∃! q, attachesTo k θ z (L x) i j q := fun i j hij => by
    obtain ⟨s, t, hst, -⟩ := (mem_tailPairs ((n1 i).ridge _) ((n1 j).ridge _)).1 (lL i j hij).1
    simp only [hatt]
    exact attach_unique gapOnce stripLift follow tailIndex (hH j) (hA i j hij) ⟨s, t, hst⟩
  refine ⟨one, fun i j a hij hia hja => ?_⟩
  have hp : ∀ i, z i ≠ z a → Attached (ray F θ (z a) (h x)) (z a) (J a)
      (crv (ln F θ (z i) (h x)) (z i)) (port k θ z (L x) i a) := fun i hi =>
    (hatt i a _).1 (Classical.epsilon_spec (one i a hi).exists)
  have hw := walk_winds gapOnce stripLift tailIndex tailShift freeTail (hH a) hij (hA i a hia)
    (hA j a hja) (hB i a hia).1 (hB j a hja).1 (hB j a hja).2 (lL i j hij) (lR j i hij.symm)
    (hp i hia) (hp j hja)
  show (walkAround z (L x) (R x) i j).winds (z a) _
  unfold walkAround treeJoin
  rw [bL, bL, bR, bR]
  exact hw

end IGBlueprint.Lib.N31_6Fin
