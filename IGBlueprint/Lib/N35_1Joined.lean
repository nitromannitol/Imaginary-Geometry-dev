import IGBlueprint.Lib.N35_1Boundary
import IGBlueprint.Lib.N35_1Circle
import IGBlueprint.Lib.N30_4Fin
import IGBlueprint.Lib.N30_2FinG
import IGBlueprint.Lib.N30_5FinMixRun
import IGBlueprint.Lib.N29_2Reindex
import IGBlueprint.Lib.N26_1GeometricRead

/-!
# Node 35.1: one integer for all escaping labels

Two labels are explored up to their exits from one compact exit window.  Node 30.4 reads the
difference of their two integer coordinates from the geometry of the record, on the sample whose
rays are independent of the field.  The other sample has the same law of rays and the same
geometry, so it has the same difference.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N35_1

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2FinG
  IGBlueprint.Lib.N30_2Meas

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### One reader of the lift-free rays from the geometry -/

private theorem noLift_reader {b : Background} {k θ : ℝ} {z : ℂ} {h h' : Ω → Fld b.U}
    {γ γ' : Ω → Ray} (hk : flowing k) (hf : b.fits (.flow k 0 0)) (hu : b.U ≠ ⊤)
    (hs : RaySample b (.flow k 0 0) P z θ h γ)
    (hs' : RaySample b (.flow k 0 0) P z θ h' γ') (n : ℕ) :
    ∃ R : OpenPath → ℝ × PlaneRay, Measurable R ∧
      (∀ᵐ x ∂P, R (Ray.geometry b.U z (γ x)) =
        (Ray.endTime (around b.U z) (γ x) n,
          (γ x n).noLift (Ray.endTime (around b.U z) (γ x) n))) ∧
      (∀ᵐ x ∂P, R (Ray.geometry b.U z (γ' x)) =
        (Ray.endTime (around b.U z) (γ' x) n,
          (γ' x n).noLift (Ray.endTime (around b.U z) (γ' x) n))) := by
  set V := around b.U z with hVdef
  obtain ⟨hV, hE, hJ, -⟩ := N26_3.proper_sample hk hf hu hs
  have hp : (Seed.flow k 0 0).good := N26_1.flow_seed_good hk
  have hUniq : N26_1.ExitUniquePremise (Seed.flow k 0 0) (around b.U z)
      (fun w => b.m (w + z) + θ * (Seed.flow k 0 0).σ) :=
    fun W hW => ((n22_1 _ _ _ hp hV).1 W hW).1
  have hW := (hE.1 n).1
  have hJ' := N26_1.exitJoint_spec_of_premise hUniq hW
  have hPass := N26_1.exitJoint_passive_ae hp hV hW (hE.1 (n + 1)).1 (hE.1 n).2 hUniq
  have hτ := N26_1.geometricExit_to_exitStop (N26_1.exitTime_geometricExit hJ')
  obtain ⟨-, f, hf', hfe⟩ := N26_1.recovers_noLift_of_prefix hJ' hPass hτ
  have hproj := hJ.2.2 n
  have hG : Measurable (fun y : MaxPair (around b.U z) => (y.1 n, y.2)) :=
    ((measurable_pi_apply n).comp measurable_fst).prodMk measurable_snd
  let R := fun Z : OpenPath => f (N26_3.shiftCode (-z) Z n)
  have hR : Measurable R :=
    hf'.comp ((measurable_pi_apply n).comp (N26_3.shift_code (-z)).1)
  have key : ∀ (h'' : Ω → Fld b.U) (γ'' : Ω → Ray),
      RaySample b (.flow k 0 0) P z θ h'' γ'' →
      ∀ᵐ x ∂P, R (Ray.geometry b.U z (γ'' x)) =
        (Ray.endTime V (γ'' x) n, (γ'' x n).noLift (Ray.endTime V (γ'' x) n)) := by
    intro h'' γ'' hs''
    have hlaw := hs''.2.2
    dsimp only at hlaw
    rw [if_neg hu] at hlaw
    have hmap := AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hlaw.1
    rw [hlaw.2, hproj.2] at hmap
    have hcomp := hG.comp_aemeasurable hlaw.1
    have hfe' := hfe
    rw [hmap] at hfe'
    filter_upwards [ae_of_ae_map hcomp hfe'] with x hx
    have hZ : N26_3.shiftCode (-z) (Ray.geometry b.U z (γ'' x)) = Ray.code V (γ'' x) :=
      (N26_3.shift_code z).2 (Ray.code V (γ'' x))
    show f (N26_3.shiftCode (-z) (Ray.geometry b.U z (γ'' x)) n) = _
    rw [hZ]
    exact hx
  exact ⟨R, hR, key h γ hs, key h' γ' hs'⟩

/-! ### Requests at compact exits, as functions of the raw rays -/

/-- The end time of level `n` of the ray `k`. -/
private def tmJ (U : Window) (z : Fin 2 → ℂ) (n : ℕ) (k : Fin 2) (g : Fin 2 → Ray) : ℝ :=
  endM U z n (g, ⟨k, .seed, false⟩)

/-- The request of the ray `k` at its exit of level `n`. -/
private def rqJ (U : Window) (z : Fin 2 → ℂ) (n : ℕ) (k : Fin 2) (g : Fin 2 → Ray) : Request 2 :=
  ⟨k, .cut (tmJ U z n k g), false⟩

/-- The geometric report entry of a request, as a measurable function. -/
private def entJ (U : Window) (z : Fin 2 → ℂ) (g : Fin 2 → Ray) (r : Request 2) :
    Fin 2 × RayCut × Bool × Ray :=
  let q := enM U z (g, r)
  (q.1, q.2.1, false, Ray.addIndex q.2.2.1 (-q.2.2.2))

private def ztJ (U : Window) (z : Fin 2 → ℂ) (n : ℕ) (g : Fin 2 → Ray) : Reports 2 :=
  [entJ U z g (rqJ U z n 0 g), entJ U z g (rqJ U z n 1 g)]

/-- The index of the ray `k` at its first exit. -/
private def indJ (U : Window) (z : Fin 2 → ℂ) (k : Fin 2) (g : Fin 2 → Ray) : ℤ :=
  (enM U z (g, ⟨k, .full, false⟩)).2.2.2

private theorem measurable_tmJ (U : Window) (z : Fin 2 → ℂ) (n : ℕ) (k : Fin 2) :
    Measurable (tmJ U z n k) :=
  (measurable_endM U z n).comp (measurable_id.prodMk measurable_const)

private theorem measurable_rqJ (U : Window) (z : Fin 2 → ℂ) (n : ℕ) (k : Fin 2) :
    Measurable (rqJ U z n k) :=
  measurable_comap_iff.2 (measurable_const.prodMk
    ((N25_1Fin.measurable_cutOf.comp (measurable_tmJ U z n k)).prodMk measurable_const))

private theorem measurable_addIndexR {α : Type} [MeasurableSpace α] {ρ : α → Ray} {j : α → ℤ}
    (hρ : Measurable ρ) (hj : Measurable j) : Measurable fun a => Ray.addIndex (ρ a) (j a) :=
  measurable_pi_iff.2 fun m =>
    N22_1Fin.measurable_addIndexP.comp (hj.prodMk ((measurable_pi_apply m).comp hρ))

private theorem measurable_entJ (U : Window) (z : Fin 2 → ℂ) {r : (Fin 2 → Ray) → Request 2}
    (hr : Measurable r) : Measurable fun g => entJ U z g (r g) := by
  have h : Measurable fun g => enM U z (g, r g) :=
    (measurable_enM U z).comp (measurable_id.prodMk hr)
  exact (measurable_fst.comp h).prodMk ((measurable_fst.comp (measurable_snd.comp h)).prodMk
    (measurable_const.prodMk (measurable_addIndexR
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp h)))
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp h))).neg)))

private theorem meas_someJ {α : Type} [MeasurableSpace α] : Measurable (some : α → Option α) := by
  refine measurable_generateFrom fun B hB => ?_
  rcases hB with rfl | ⟨A, hA, rfl⟩
  · have e : (some : α → Option α) ⁻¹' {none} = ∅ := by ext a; simp
    rw [e]; exact MeasurableSet.empty
  · rwa [preimage_image_eq _ (Option.some_injective _)]

private theorem meas_pair {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {a b : α → β}
    (ha : Measurable a) (hb : Measurable b) : Measurable fun x => [a x, b x] := by
  refine measurable_comap_iff.2 (measurable_pi_iff.2 fun i => ?_)
  match i with
  | 0 => exact meas_someJ.comp ha
  | 1 => exact meas_someJ.comp hb
  | (i+2) => exact measurable_const

private theorem meas_single {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {a : α → β}
    (ha : Measurable a) : Measurable fun x => [a x] := by
  refine measurable_comap_iff.2 (measurable_pi_iff.2 fun i => ?_)
  match i with
  | 0 => exact meas_someJ.comp ha
  | (i+1) => exact measurable_const

private theorem measurable_ztJ (U : Window) (z : Fin 2 → ℂ) (n : ℕ) : Measurable (ztJ U z n) :=
  meas_pair (measurable_entJ U z (measurable_rqJ U z n 0))
    (measurable_entJ U z (measurable_rqJ U z n 1))

private theorem measurable_indJ (U : Window) (z : Fin 2 → ℂ) (k : Fin 2) :
    Measurable (indJ U z k) := by
  have h : Measurable fun g : Fin 2 → Ray => enM U z (g, ⟨k, .full, false⟩) :=
    (measurable_enM U z).comp (measurable_id.prodMk measurable_const)
  exact measurable_snd.comp (measurable_snd.comp (measurable_snd.comp h))

private theorem entJ_cut {U : Window} {z : Fin 2 → ℂ} {g : Fin 2 → Ray} (hg : g ∈ GFam 2)
    (i : Fin 2) (t : ℝ) (b : Bool) :
    entJ U z g ⟨i, .cut t, b⟩ = (i, .cut t, false,
      Ray.addIndex (fun m => (g i m).absolute t)
        (-(RayCut.cut t).index (around U (z i)) (g i))) := by
  unfold entJ
  rw [enM_eq (q := (g, ⟨i, .cut t, b⟩)) hg]
  rfl

private theorem indJ_eq {U : Window} {z : Fin 2 → ℂ} {g : Fin 2 → Ray} (hg : g ∈ GFam 2)
    (k : Fin 2) : indJ U z k g = (g k 0).index (Ray.endTime (around U (z k)) (g k) 0) := by
  unfold indJ
  rw [enM_eq (q := (g, ⟨k, .full, false⟩)) hg]
  rfl

private theorem tmJ_eq {U : Window} {z : Fin 2 → ℂ} {g : Fin 2 → Ray} (hg : g ∈ GFam 2)
    (n : ℕ) (k : Fin 2) : tmJ U z n k g = Ray.endTime (around U (z k)) (g k) n :=
  endM_eq (q := (g, ⟨k, .seed, false⟩)) hg

/-! ### The clock at the end of a level -/

private theorem atClock_endTime {p : Seed} {U : Window} {z : ℂ} {g : Ray}
    (h : Rg p (around U z) g) (n : ℕ) :
    Ray.atClock (around U z) g (Ray.endTime (around U z) g n) = g n := by
  set V := around U z with hVdef
  have hw := N28_2Fin.walks_of_rg h
  unfold Ray.atClock
  set S : Set ℕ := {k | Ray.endTime V g n ≤ Ray.endTime V g k} with hS
  have hne : S.Nonempty := ⟨n, show Ray.endTime V g n ≤ Ray.endTime V g n from le_rfl⟩
  have h1 : Ray.endTime V g n ≤ Ray.endTime V g (sInf S) := Nat.sInf_mem hne
  have h2 : sInf S ≤ n :=
    Nat.sInf_le (show Ray.endTime V g n ≤ Ray.endTime V g n from le_rfl)
  have h3 : Ray.endTime V g (sInf S) = Ray.endTime V g n :=
    le_antisymm (N30_1Fin.endTime_mono hw h2) h1
  have h4 : g (sInf S) = g n := by
    have a := N30_5FinMix.abs_et h n (sInf S)
    rw [min_eq_right h2, h3, N30_5FinMix.abs_et h n n, min_self] at a
    exact a.symm
  show (g (sInf S)).absolute (Ray.endTime V g n) = g n
  rw [h4, N30_5FinMix.abs_et h n n, min_self]

private theorem front_endTime {p : Seed} {U : Window} {z : ℂ} {g : Ray}
    (h : Rg p (around U z) g) (n : ℕ) :
    Ray.front U z g (Ray.endTime (around U z) g n) = Ray.geometry U z g n := by
  unfold Ray.front
  rw [atClock_endTime h]
  rfl

/-! ### The survey of two labels -/

variable {a : ℂ} {R m θ : ℝ} {w : ℕ → ℂ} {A : View351 a R Ω}

private theorem connected_of_meet {K : Fin 2 → Set ℂ} {x : Fin 2 → ℂ}
    (hK : ∀ k, IsPreconnected (K k)) (hx : ∀ k, x k ∈ K k) (hne : (K 0 ∩ K 1).Nonempty) :
    x 0 ∈ connectedComponentIn (⋃ l, K l) (x 1) := by
  have hp : IsPreconnected (K 0 ∪ K 1) := by
    obtain ⟨y, h0, h1⟩ := hne
    exact IsPreconnected.union y h0 h1 (hK 0) (hK 1)
  have hsub : K 0 ∪ K 1 ⊆ ⋃ l, K l := union_subset (subset_iUnion K 0) (subset_iUnion K 1)
  exact hp.subset_connectedComponentIn (Or.inr (hx 1)) hsub (Or.inl (hx 0))

private theorem survey351 {z' : ℕ → ℂ} (hR : 0 < R)
    (hv : A.sample.valid P (fun _ => m) 2 θ z' w)
    (hI : IndependentOver P A.sample.field A.sample.extra)
    (sel : Fin 2 → ℕ) (hsel : Function.Injective sel) (n : ℕ) :
    ∃ F : Reports 2 → (Fin 2 → Fin 2 → Option ℤ), Measurable F ∧ ∀ᵐ x ∂P,
      let U := ext351 a R
      let c := fun k => w (sel k)
      let g := fun k => A.sample.extra x (sel k)
      (F (ztJ U c n g) 0 1 = none ∨
        F (ztJ U c n g) 0 1 = some (indJ U c 0 g - indJ U c 1 g)) ∧
      (((Ray.geometry U (c 0) (g 0) n).finiteTrace ∩
          (Ray.geometry U (c 1) (g 1) n).finiteTrace).Nonempty →
        F (ztJ U c n g) 0 1 = some (indJ U c 0 g - indJ U c 1 g)) := by
  obtain ⟨-, -, -, hk, hf, hP, hlaw, hs⟩ := hv
  set U := ext351 a R with hUdef
  set c : Fin 2 → ℂ := fun k => w (sel k) with hc
  have hU : U ≠ ⊤ := ext351_ne_top hR
  let b : Background := Background.proper U (fun _ => m)
  let d : Survey 2 := ⟨b, Seed.flow 2 0 0, c, fun _ => θ⟩
  let γ : Ω → Fin 2 → Ray := fun x k => A.sample.extra x (sel k)
  let r : SurveyRun d 2 Ω := ⟨A.sample.field, γ, fun x k => rqJ U c n k (γ x)⟩
  have hp : (Seed.flow 2 0 0).good := N26_1.flow_seed_good hk
  have hγ : AEMeasurable γ P := aemeasurable_pi_iff.2 fun k => (hs (sel k)).2.1
  have hsm : d.samples P r.h r.γ :=
    ⟨hp, by norm_num [d, Seed.flow], Or.inl rfl, hf, hP, hlaw, fun k => hs (sel k),
      N29_2.independentOver_precomp_map hI sel hsel (fun _ => id) (fun _ => measurable_id)⟩
  have hRg : ∀ᵐ x ∂P, ∀ k, Rg (Seed.flow 2 0 0) (around U (c k)) (γ x k) :=
    ae_all_iff.2 fun k => N27_5FinHR.ae_rg1 hp hf (hs (sel k))
  have hlist : ∀ x, List.ofFn (r.s x) = [rqJ U c n 0 (γ x), rqJ U c n 1 (γ x)] := fun x => by
    simp [r, List.ofFn_succ]
  have hrep : ∀ᵐ x ∂P, ∀ l : RequestList 2, (∀ q ∈ l, ∃ t : ℝ, q.atCut = .cut t) →
      Request.report U c (γ x) l .geometric = l.map (entJ U c (γ x)) := by
    filter_upwards [hRg] with x hx l hl
    have hG : γ x ∈ GFam 2 := gfam_of_rg hx
    unfold Request.report
    refine List.map_congr_left fun q hq => ?_
    obtain ⟨t, ht⟩ := hl q hq
    obtain ⟨i, cq, bq⟩ := q
    obtain rfl : cq = .cut t := ht
    rw [entJ_cut hG]
    simp [Request.shows, Request.index, RayCut.sample]
  have hcuts : ∀ (x : Ω) (l : RequestList 2), (∀ q ∈ l, q ∈ List.ofFn (r.s x)) →
      ∀ q ∈ l, ∃ t : ℝ, q.atCut = .cut t := by
    intro x l hl q hq
    have := hl q hq
    rw [hlist] at this
    rcases List.mem_pair.1 this with rfl | rfl <;> exact ⟨_, rfl⟩
  have htake : ∀ j : ℕ, j ≤ 2 → AEMeasurable (fun x =>
      Request.report U c (γ x) ((List.ofFn (r.s x)).take j) .geometric) P := by
    intro j hj
    have hm : Measurable fun g : Fin 2 → Ray =>
        ([rqJ U c n 0 g, rqJ U c n 1 g].take j).map (entJ U c g) := by
      have e0 := measurable_entJ U c (measurable_rqJ U c n 0)
      have e1 := measurable_entJ U c (measurable_rqJ U c n 1)
      match j, hj with
      | 0, _ => exact measurable_const
      | 1, _ => exact meas_single e0
      | 2, _ => exact meas_pair e0 e1
    refine (hm.comp_aemeasurable hγ).congr ?_
    filter_upwards [hrep] with x hx
    show _ = Request.report U c (γ x) ((List.ofFn (r.s x)).take j) .geometric
    rw [hx _ (hcuts x _ fun q hq => List.mem_of_mem_take hq), hlist]
    rfl
  have hgeo : r.geometric P := by
    refine ⟨?_, fun j => ?_⟩
    · have hm : Measurable fun g : Fin 2 → Ray => fun k => rqJ U c n k g :=
        measurable_pi_iff.2 fun k => measurable_rqJ U c n k
      exact hm.comp_aemeasurable hγ
    have hj : j.val ≤ 2 := j.isLt.le
    have hI' : ∀ x, (r.s x j).label = j := fun x => rfl
    have hcx : ∀ x, (r.s x j).atCut = .cut (tmJ U c n j (γ x)) := fun x => rfl
    have hnow : ∀ (x : Ω) (t : ℝ),
        (List.ofFn (r.s x)).take j.val ++ [⟨(r.s x j).label, .cut t, true⟩] =
          (List.ofFn (r.s x)).take j.val ++ [⟨j, .cut t, true⟩] := fun x t => rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · filter_upwards [hRg] with x hx
      show RayCut.valid (around U (c j)) (γ x j) (.cut (tmJ U c n j (γ x)))
      exact ⟨n, (tmJ_eq (gfam_of_rg hx) n j).le⟩
    · refine ⟨htake j.val hj, fun _ => (j, false), measurable_const, ae_of_all _ fun x => ?_⟩
      show (j, false) = ((r.s x j).label, decide ((r.s x j).atCut = .seed))
      rw [hI', hcx]
      simp
    · refine ⟨?_, fun _ => false, measurable_const, ae_of_all _ fun x => rfl⟩
      have e : ∀ᵐ x ∂P, Request.report U c (γ x)
            ((List.ofFn (r.s x)).take (j.val + 1)) .geometric =
          Request.report U c (γ x)
            ((List.ofFn (r.s x)).take j.val ++ [⟨j, .cut (tmJ U c n j (γ x)), true⟩]) .geometric := by
        filter_upwards [hRg] with x hx
        have hG : γ x ∈ GFam 2 := gfam_of_rg hx
        have hl : (List.ofFn (r.s x)).take (j.val + 1) =
            (List.ofFn (r.s x)).take j.val ++ [r.s x j] := by
          rw [hlist]
          fin_cases j <;> rfl
        rw [hl]
        unfold Request.report
        rw [List.map_append, List.map_append]
        have horig : ∀ l : RequestList 2, Request.origin U c (γ x) l = 0 := fun l => by
          unfold Request.origin; rw [if_neg hU]
        simp only [horig]
        rfl
      refine (htake (j.val + 1) j.isLt).congr ?_
      filter_upwards [e] with x hx
      exact hx
    · intro t
      set S : Set (Reports 2) := {l | l[j.val]? ∈ some ''
        {e : Fin 2 × RayCut × Bool × Ray | (e.2.2.2 n).η t ∉ points (exhauster (around U (c j)) n)}}
        with hS
      have hE : MeasurableSet {e : Fin 2 × RayCut × Bool × Ray |
          (e.2.2.2 n).η t ∉ points (exhauster (around U (c j)) n)} := by
        have h1 : Measurable fun e : Fin 2 × RayCut × Bool × Ray => (e.2.2.2 n).η t :=
          (N27_1.Q025.measurable_evalη t).comp ((measurable_pi_apply n).comp
            (measurable_snd.comp (measurable_snd.comp measurable_snd)))
        exact h1 (exhauster (around U (c j)) n).isOpen.measurableSet.compl
      have hSm : MeasurableSet S := by
        have h1 : Measurable fun l : Reports 2 => l[j.val]? :=
          (measurable_pi_apply j.val).comp (comap_measurable fun l : Reports 2 => fun i : ℕ => l[i]?)
        exact h1 (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, hE, rfl⟩))
      refine ⟨(fun x => Request.report U c (γ x)
          ((List.ofFn (r.s x)).take j.val ++ [⟨j, .cut t, true⟩]) .geometric) ⁻¹' S,
        ⟨S, hSm, rfl⟩, ?_⟩
      filter_upwards [hRg] with x hx
      have hw := N28_2Fin.walks_of_rg (hx j)
      show tmJ U c n j (γ x) ≤ t ↔ (Request.report U c (γ x)
          ((List.ofFn (r.s x)).take j.val ++ [⟨j, .cut t, true⟩]) .geometric) ∈ S
      have hlen : ((List.ofFn (r.s x)).take j.val).length = j.val := by
        simp [j.isLt.le]
      have hget : ((List.ofFn (r.s x)).take j.val ++ [(⟨j, .cut t, true⟩ : Request 2)])[j.val]? =
          some ⟨j, .cut t, true⟩ := by
        rw [List.getElem?_append_right hlen.le, hlen, Nat.sub_self]
        rfl
      rw [tmJ_eq (gfam_of_rg hx), N27_3K9.endTime_le_iff hw, hS, mem_setOf_eq]
      unfold Request.report
      rw [List.getElem?_map, hget, Option.map_some, (Option.some_injective _).mem_set_image,
        mem_setOf_eq]
      show _ ↔ (γ x j n).η (min t t) ∉ _
      rw [min_self]
  have hcomp : r.compact P := ae_of_all _ fun x i => by
    show RayCut.cut (tmJ U c n i (γ x)) ≠ .full
    simp
  obtain ⟨⟨M, -, -, -, hcl⟩, -⟩ := N30_4Fin.n30_4 P r ⟨hsm, Or.inl hgeo⟩ hcomp
  obtain ⟨-, F, hF, hFe⟩ := (hcl hgeo).1
  refine ⟨F, hF, ?_⟩
  filter_upwards [hFe, hRg, hrep] with x hx hg hr'
  have hG : γ x ∈ GFam 2 := gfam_of_rg hg
  have hZ : r.Z x = ztJ U c n (γ x) := by
    show Request.report U c (γ x) (List.ofFn (r.s x)) .geometric = _
    rw [hr' _ (hcuts x _ fun q hq => hq), hlist]
    rfl
  have hJ : ∀ k : Fin 2, r.J x k = indJ U c k (γ x) := by
    intro k
    have hact : r.active x k := by
      show RayCut.cut (tmJ U c n k (γ x)) ≠ .seed
      simp
    have horig : r.origin x = 0 := by
      show Request.origin U c (γ x) (List.ofFn (r.s x)) = 0
      unfold Request.origin; rw [if_neg hU]
    unfold SurveyRun.J
    rw [if_pos hact, horig, sub_zero, indJ_eq hG]
    show (γ x k 0).index (min (tmJ U c n k (γ x)) (Ray.endTime (around U (c k)) (γ x k) 0)) = _
    rw [tmJ_eq hG, min_eq_right (N30_1Fin.endTime_mono (N28_2Fin.walks_of_rg (hg k))
      (Nat.zero_le n))]
  have h01 : F (ztJ U c n (γ x)) 0 1 =
      if r.sameComponent x 0 1 then some (indJ U c 0 (γ x) - indJ U c 1 (γ x)) else none := by
    rw [← hZ, hx]
    show (if r.sameComponent x 0 1 then some (r.J x 0 - r.J x 1) else none) = _
    rw [hJ, hJ]
  refine ⟨?_, fun hne => ?_⟩
  · show F (ztJ U c n (γ x)) 0 1 = none ∨
      F (ztJ U c n (γ x)) 0 1 = some (indJ U c 0 (γ x) - indJ U c 1 (γ x))
    rw [h01]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  show F (ztJ U c n (γ x)) 0 1 = some (indJ U c 0 (γ x) - indJ U c 1 (γ x))
  have hsame : r.sameComponent x 0 1 := by
    have hact : ∀ k : Fin 2, r.active x k := fun k => by
      show RayCut.cut (tmJ U c n k (γ x)) ≠ .seed
      simp
    have hpc : ∀ k, r.pieces x k = (Ray.geometry U (c k) (γ x k) n).finiteTrace := by
      intro k
      unfold SurveyRun.pieces
      rw [if_pos (hact k)]
      show (Ray.front U (c k) (γ x k) (tmJ U c n k (γ x))).finiteTrace = _
      rw [tmJ_eq hG, front_endTime (hg k)]
    have hex : ∀ k : Fin 2, IsPreconnected (Ray.geometry U (c k) (γ x k) n).finiteTrace ∧
        c k ∈ (Ray.geometry U (c k) (γ x k) n).finiteTrace := by
      intro k
      have h := (exits351 hR (z := c k) (γ := γ x k) (hg k).ex (hg k).cons
        (fun i => ⟨((hg k).cons i).1, (N28_2Fin.walks_of_rg (hg k)).geo i⟩)).1 n
      exact ⟨h.2.2.1, h.2.2.2⟩
    refine ⟨hact 0, hact 1, ?_⟩
    show c 0 ∈ connectedComponentIn (⋃ l, r.pieces x l) (c 1)
    have e : r.pieces x = fun k => (Ray.geometry U (c k) (γ x k) n).finiteTrace := funext hpc
    rw [e]
    exact connected_of_meet (fun k => (hex k).1) (fun k => (hex k).2) hne
  rw [h01, if_pos hsame]

/-! ### Two escaping branches meet at some level -/

private theorem meet351 (hR : 0 < R) {p : Seed} {z₀ z₁ : ℂ} {g₀ g₁ : Ray}
    (h₀ : Rg p (around (ext351 a R) z₀) g₀) (h₁ : Rg p (around (ext351 a R) z₁) g₁)
    (hO : ∃ δ : ℝ, 0 < δ ∧ ∀ n, ∀ v ∈ (Ray.geometry (ext351 a R) z₀ g₀ n).finiteTrace,
      R + δ ≤ ‖v-a‖)
    (hm : ∃ ρ : ℝ, ∀ v : ℂ, ρ < ‖v-a‖ →
      (v ∈ branch351 (Ray.geometry (ext351 a R) z₀ g₀) ↔
        v ∈ branch351 (Ray.geometry (ext351 a R) z₁ g₁))) :
    ∃ n, ((Ray.geometry (ext351 a R) z₀ g₀ n).finiteTrace ∩
      (Ray.geometry (ext351 a R) z₁ g₁ n).finiteTrace).Nonempty := by
  set U := ext351 a R with hUdef
  have hU : U ≠ ⊤ := ext351_ne_top hR
  have hw₀ := N28_2Fin.walks_of_rg h₀
  have ex₀ := exits351 hR (z := z₀) (γ := g₀) h₀.ex h₀.cons
    (fun i => ⟨(h₀.cons i).1, hw₀.geo i⟩)
  have ex₁ := exits351 hR (z := z₁) (γ := g₁) h₁.ex h₁.cons
    (fun i => ⟨(h₁.cons i).1, (N28_2Fin.walks_of_rg h₁).geo i⟩)
  obtain ⟨δ, hδ, hO⟩ := hO
  obtain ⟨ρ, hρ⟩ := hm
  set top : ℝ := max ρ (R + δ) + 1 with htop
  set K : Set ℂ := (fun v => v - z₀) '' {v | R + δ ≤ ‖v-a‖ ∧ ‖v-a‖ ≤ top} with hKdef
  have hK : IsCompact K := by
    refine IsCompact.image ?_ (continuous_id.sub continuous_const)
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
    · refine (Metric.isBounded_closedBall (x := a) (r := top)).subset fun v hv => ?_
      rw [mem_closedBall, dist_eq_norm]
      exact hv.2
  have hKV : K ⊆ points (around U z₀) := by
    rintro u ⟨v, hv, rfl⟩
    rw [N25_6Fin.points_around hU]
    show v - z₀ + z₀ ∈ points U
    rw [sub_add_cancel, hUdef, points_ext351]
    show R < ‖v-a‖
    linarith [hv.1]
  set E := exhauster (around U z₀) with hEdef
  have hmono : Monotone fun i => points (E i) :=
    monotone_nat_of_le_succ fun i => subset_closure.trans (hw₀.nestedCl i)
  obtain ⟨n, hn⟩ : ∃ n, K ⊆ points (E n) := by
    refine hK.elim_directed_cover (fun i => points (E i)) (fun i => (E i).isOpen) ?_
      (hmono.directed_le)
    rw [h₀.ex.2]
    exact hKV
  set q : ℂ := (g₀ n).η (Ray.endTime (around U z₀) g₀ n) with hq
  have hout : q ∉ points (E n) :=
    (N27_3K9.endTime_le_iff hw₀ n _).1 le_rfl
  have hmem : q + z₀ ∈ (Ray.geometry U z₀ g₀ n).finiteTrace := by
    have h2 : (Ray.geometry U z₀ g₀ n).finiteTrace =
        (fun u => u + z₀) '' (g₀ n).trace (Ray.endTime (around U z₀) g₀ n) :=
      (N26_3.move_trace (hw₀.geo n) z₀).1
    rw [h2]
    exact ⟨q, Or.inr ⟨_, mem_Iic.2 le_rfl, rfl⟩, rfl⟩
  have hin : R + δ ≤ ‖q + z₀ - a‖ := hO n _ hmem
  have hfar : ρ < ‖q + z₀ - a‖ := by
    by_contra hcon
    refine hout (hn ⟨q + z₀, ⟨hin, ?_⟩, by simp⟩)
    have : ρ ≤ max ρ (R + δ) := le_max_left _ _
    linarith [not_lt.1 hcon]
  have hb : q + z₀ ∈ branch351 (Ray.geometry U z₀ g₀) := mem_iUnion.2 ⟨n, hmem⟩
  obtain ⟨n', hn'⟩ := mem_iUnion.1 ((hρ _ hfar).1 hb)
  exact ⟨max n n', q + z₀, ex₀.2 (le_max_left _ _) hmem, ex₁.2 (le_max_right _ _) hn'⟩

/-! ### The geometry record as a function of the two branches -/

private def psiJ (T : Fin 2 → ℕ → OpenPath → ℝ × PlaneRay) (n : ℕ) (Y : Fin 2 → OpenPath)
    (k : Fin 2) : Fin 2 × RayCut × Bool × Ray :=
  (k, .cut (T k n (Y k)).1, false, fun j =>
    (T k (min j n) (Y k)).2.addIndex
      (-(idxv (evalU ((T k (min j n) (Y k)).2, (T k 0 (Y k)).1)))))

private theorem addIndex_addIndex (e : PlaneRay) (i j : ℤ) :
    (e.addIndex i).addIndex j = e.addIndex (i + j) := by
  unfold PlaneRay.addIndex
  congr 1
  funext s
  push_cast
  ring

private theorem entry_eq_psi {p : Seed} {U : Window} {z : Fin 2 → ℂ} {g : Fin 2 → Ray}
    (hg : ∀ k, Rg p (around U (z k)) (g k)) (T : Fin 2 → ℕ → OpenPath → ℝ × PlaneRay)
    (Y : Fin 2 → OpenPath) (n : ℕ)
    (hT : ∀ k j, T k j (Y k) = (Ray.endTime (around U (z k)) (g k) j,
      (g k j).noLift (Ray.endTime (around U (z k)) (g k) j))) (k : Fin 2) :
    entJ U z g (rqJ U z n k g) = psiJ T n Y k := by
  have hG : g ∈ GFam 2 := gfam_of_rg hg
  have hw := N28_2Fin.walks_of_rg (hg k)
  set V := around U (z k) with hV
  set t : ℕ → ℝ := fun j => Ray.endTime V (g k) j with ht
  have h0n : t 0 ≤ t n := N30_1Fin.endTime_mono hw (Nat.zero_le n)
  unfold rqJ
  rw [entJ_cut hG, tmJ_eq hG]
  unfold psiJ
  rw [hT]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun j => ?_)))
  show ((g k j).absolute (t n)).addIndex (-(RayCut.cut (t n)).index V (g k)) = _
  have hidx : (RayCut.cut (t n)).index V (g k) = (g k 0).index (t 0) := by
    show (g k 0).index (min (t n) (t 0)) = _
    rw [min_eq_right h0n]
  dsimp only
  rw [hidx, hT, hT]
  set i := min j n with hi
  have habs : (g k j).absolute (t n) = g k i := N30_5FinMix.abs_et (hg k) j n
  have habs0 : (g k i).absolute (t 0) = g k 0 := by
    have h := N30_5FinMix.abs_et (hg k) i 0
    rwa [Nat.min_zero] at h
  have hfix : (g k i).absolute (t i) = g k i := by
    have h := N30_5FinMix.abs_et (hg k) i i
    rwa [min_self] at h
  set ρ : PlaneRay := (g k i).noLift (t i) with hρ
  set ni : ℤ := (g k i).index (t i) with hni
  have hρi : ρ.addIndex ni = g k i := by
    rw [hρ, hni, N26_1.noLift_addIndex_eq_absolute, hfix]
  have hgood : g k i ∈ N22_1Fin.Good := ((hg k).adm i).good
  have hcont : Cont ρ := by
    obtain ⟨hU', hη', hX'⟩ := hgood
    refine ⟨?_, ?_⟩
    · show Continuous fun s => fracTurn ((g k i).U (t i)) +
        ((g k i).U (min s (t i)) - (g k i).U (t i))
      exact continuous_const.add ((hU'.comp (continuous_id.min continuous_const)).sub
        continuous_const)
    · exact hη'.comp (continuous_const.min continuous_id)
  have hidxρ : idxv (evalU (ρ, t 0)) = (g k 0).index (t 0) - ni := by
    have hU0 : ρ.U (t 0) = (g k i).U (t 0) + ((-ni : ℤ) : ℝ) * fullTurn := by
      have h1 : (ρ.addIndex ni).U (t 0) = (g k i).U (t 0) := by rw [hρi]
      have h2 : (ρ.addIndex ni).U (t 0) = ρ.U (t 0) + (ni : ℝ) * fullTurn := rfl
      push_cast
      linarith
    have hU1 : (g k i).U (t 0) = (g k 0).U (t 0) := by
      have h1 : ((g k i).absolute (t 0)).U (t 0) = (g k 0).U (t 0) := by rw [habs0]
      have h2 : ((g k i).absolute (t 0)).U (t 0) = (g k i).U (min (t 0) (t 0)) := rfl
      rw [h2, min_self] at h1
      exact h1
    unfold evalU
    rw [if_pos hcont, hU0, idxv_add_int, hU1, ← index_eq_idxv]
    ring
  show ((g k j).absolute (t n)).addIndex (-(g k 0).index (t 0)) =
    ρ.addIndex (-(idxv (evalU (ρ, t 0))))
  rw [habs, hidxρ, ← hρi, addIndex_addIndex]
  congr 1
  ring

private theorem measurable_psiJ {T : Fin 2 → ℕ → OpenPath → ℝ × PlaneRay}
    (hT : ∀ k j, Measurable (T k j)) (n : ℕ) :
    Measurable fun Y : Fin 2 → OpenPath => [psiJ T n Y 0, psiJ T n Y 1] := by
  have h1 : ∀ k j, Measurable fun Y : Fin 2 → OpenPath => T k j (Y k) := fun k j =>
    (hT k j).comp (measurable_pi_apply k)
  have h2 : ∀ k, Measurable fun Y => psiJ T n Y k := by
    intro k
    refine measurable_const.prodMk ((N25_1Fin.measurable_cutOf.comp
      (measurable_fst.comp (h1 k n))).prodMk (measurable_const.prodMk
        (measurable_pi_iff.2 fun j => ?_)))
    refine N22_1Fin.measurable_addIndexP.comp
      (Measurable.prodMk ?_ (measurable_snd.comp (h1 k (min j n))))
    exact (measurable_idxv.comp (measurable_evalU.comp
      ((measurable_snd.comp (h1 k (min j n))).prodMk (measurable_fst.comp (h1 k 0))))).neg
  exact meas_pair (h2 0) (h2 1)

/-! ### The theorem -/

variable {zs : ℕ → ℂ} {B : View351 a R Ω}

/-- **One integer for all escaping labels.** -/
theorem joined351 (d : Pair351 P m θ zs w A B)
    (hm : ∀ᵐ x ∂P, ∀ i j, Outer351 a R (A.sample.additional w x) i →
      Outer351 a R (A.sample.additional w x) j →
      ∃ ρ : ℝ, ∀ v : ℂ, ρ < ‖v-a‖ →
        (v ∈ branch351 (A.sample.additional w x i) ↔
          v ∈ branch351 (A.sample.additional w x j))) :
    ∀ᵐ x ∂P, ∃ j : ℤ, ∀ i, Outer351 a R (A.sample.additional w x) i →
      (A.sample.bankIndex w x - B.sample.bankIndex w x) i = j := by
  have hR := d.radius
  set U := ext351 a R with hUdef
  have hU : U ≠ ⊤ := ext351_ne_top hR
  have hvA := d.l.1
  have hvB := d.r.1
  obtain ⟨-, -, -, hk, hf, hP, hlaw, hs⟩ := d.l.1
  obtain ⟨-, -, -, -, -, -, -, hs'⟩ := d.r.1
  have hp : (Seed.flow 2 0 0).good := N26_1.flow_seed_good hk
  have key : ∀ i j : ℕ, i ≠ j → ∀ᵐ x ∂P,
      Outer351 a R (A.sample.additional w x) i → Outer351 a R (A.sample.additional w x) j →
      (A.sample.bankIndex w x - B.sample.bankIndex w x) i =
        (A.sample.bankIndex w x - B.sample.bankIndex w x) j := by
    intro i j hij
    set sel : Fin 2 → ℕ := ![i, j] with hseldef
    have hsel : Function.Injective sel := by
      intro u v h
      fin_cases u <;> fin_cases v <;> simp_all [eq_comm]
    set c : Fin 2 → ℂ := fun k => w (sel k) with hc
    choose F hF hFe using fun n => survey351 (z' := zs) hR hvA d.indep sel hsel n
    choose T hT hTA hTB using fun (k : Fin 2) (n : ℕ) =>
      noLift_reader (b := Background.proper U (fun _ => m)) hk hf hU (hs (sel k)) (hs' (sel k)) n
    let gA : Ω → Fin 2 → Ray := fun x k => A.sample.extra x (sel k)
    let gB : Ω → Fin 2 → Ray := fun x k => B.sample.extra x (sel k)
    set S : Set (Fin 2 → Ray) := {g | ∀ n, F n (ztJ U c n g) 0 1 = none ∨
      F n (ztJ U c n g) 0 1 = some (indJ U c 0 g - indJ U c 1 g)} with hS
    have hSm : MeasurableSet S := by
      have e : S = ⋂ n, ({g | F n (ztJ U c n g) 0 1 = none} ∪
          ⋃ q : ℤ, ({g | F n (ztJ U c n g) 0 1 = some q} ∩
            {g | indJ U c 0 g - indJ U c 1 g = q})) := by
        ext g
        simp only [hS, mem_setOf_eq, mem_iInter, mem_union, mem_iUnion, mem_inter_iff]
        refine forall_congr' fun n => or_congr Iff.rfl ⟨fun h => ⟨_, h, rfl⟩, ?_⟩
        rintro ⟨q, h, rfl⟩
        exact h
      rw [e]
      refine MeasurableSet.iInter fun n => ?_
      have hv : Measurable fun g => F n (ztJ U c n g) 0 1 :=
        (measurable_pi_apply 1).comp ((measurable_pi_apply 0).comp
          ((hF n).comp (measurable_ztJ U c n)))
      have hsome : ∀ q : ℤ, MeasurableSet ({some q} : Set (Option ℤ)) := fun q =>
        MeasurableSpace.measurableSet_generateFrom
          (Or.inr ⟨{q}, measurableSet_singleton q, image_singleton.symm⟩)
      refine MeasurableSet.union
        (hv (MeasurableSpace.measurableSet_generateFrom (mem_insert _ _))) ?_
      refine MeasurableSet.iUnion fun q => (hv (hsome q)).inter ?_
      exact ((measurable_indJ U c 0).sub (measurable_indJ U c 1)) (measurableSet_singleton q)
    have haeA : AEMeasurable A.sample.extra P := aemeasurable_pi_iff.2 fun n => (hs n).2.1
    have haeB : AEMeasurable B.sample.extra P := aemeasurable_pi_iff.2 fun n => (hs' n).2.1
    have hrs : Measurable fun e : ℕ → Ray => fun k => e (sel k) :=
      measurable_pi_iff.2 fun k => measurable_pi_apply (sel k)
    have hA : ∀ᵐ x ∂P, gA x ∈ S := by
      filter_upwards [ae_all_iff.2 hFe] with x hx n
      exact (hx n).1
    have hB : ∀ᵐ x ∂P, gB x ∈ S := by
      have h1 : ∀ᵐ g ∂(P.map A.sample.extra).map (fun e k => e (sel k)), g ∈ S := by
        rw [AEMeasurable.map_map_of_aemeasurable hrs.aemeasurable haeA]
        exact (ae_map_iff (hrs.comp_aemeasurable haeA) hSm).2 hA
      rw [d.mates, AEMeasurable.map_map_of_aemeasurable hrs.aemeasurable haeB] at h1
      exact (ae_map_iff (hrs.comp_aemeasurable haeB) hSm).1 h1
    have hRgA : ∀ᵐ x ∂P, ∀ k, Rg (Seed.flow 2 0 0) (around U (c k)) (gA x k) :=
      ae_all_iff.2 fun k => N27_5FinHR.ae_rg1 hp hf (hs (sel k))
    have hRgB : ∀ᵐ x ∂P, ∀ k, Rg (Seed.flow 2 0 0) (around U (c k)) (gB x k) :=
      ae_all_iff.2 fun k => N27_5FinHR.ae_rg1 hp hf (hs' (sel k))
    filter_upwards [ae_all_iff.2 hFe, hB, hm, d.extra, hRgA, hRgB,
      ae_all_iff.2 fun k => ae_all_iff.2 fun n => hTA k n,
      ae_all_iff.2 fun k => ae_all_iff.2 fun n => hTB k n] with x hFx hBx hmx hex hgA hgB hxA hxB
    intro hOi hOj
    obtain ⟨n, hne⟩ : ∃ n, ((Ray.geometry U (c 0) (gA x 0) n).finiteTrace ∩
        (Ray.geometry U (c 1) (gA x 1) n).finiteTrace).Nonempty :=
      meet351 hR (hgA 0) (hgA 1) hOi (hmx i j hOi hOj)
    have h1 := (hFx n).2 hne
    have hY : ∀ k, Ray.geometry U (c k) (gB x k) = Ray.geometry U (c k) (gA x k) :=
      fun k => (congrFun hex (sel k)).symm
    have hZ : ztJ U c n (gA x) = ztJ U c n (gB x) := by
      let Y : Fin 2 → OpenPath := fun k => Ray.geometry U (c k) (gA x k)
      have eA : ∀ k, entJ U c (gA x) (rqJ U c n k (gA x)) = psiJ T n Y k :=
        entry_eq_psi hgA T Y n fun k j => hxA k j
      have eB : ∀ k, entJ U c (gB x) (rqJ U c n k (gB x)) = psiJ T n Y k :=
        entry_eq_psi hgB T Y n fun k j => by
          show T k j (Ray.geometry U (c k) (gA x k)) = _
          rw [← hY k]
          exact hxB k j
      unfold ztJ
      rw [eA, eA, eB, eB]
    have h2 := hBx n
    rw [← hZ, h1] at h2
    have h3 : indJ U c 0 (gA x) - indJ U c 1 (gA x) =
        indJ U c 0 (gB x) - indJ U c 1 (gB x) :=
      Option.some_injective _ (h2.resolve_left (Option.some_ne_none _))
    have hbA : ∀ k, indJ U c k (gA x) = A.sample.bankIndex w x (sel k) := fun k =>
      indJ_eq (gfam_of_rg hgA) k
    have hbB : ∀ k, indJ U c k (gB x) = B.sample.bankIndex w x (sel k) := fun k =>
      indJ_eq (gfam_of_rg hgB) k
    rw [hbA, hbA, hbB, hbB] at h3
    have h4 : A.sample.bankIndex w x i - A.sample.bankIndex w x j =
        B.sample.bankIndex w x i - B.sample.bankIndex w x j := h3
    show A.sample.bankIndex w x i - B.sample.bankIndex w x i =
      A.sample.bankIndex w x j - B.sample.bankIndex w x j
    omega
  have hall : ∀ᵐ x ∂P, ∀ i j : ℕ, i ≠ j →
      Outer351 a R (A.sample.additional w x) i → Outer351 a R (A.sample.additional w x) j →
      (A.sample.bankIndex w x - B.sample.bankIndex w x) i =
        (A.sample.bankIndex w x - B.sample.bankIndex w x) j :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => by
      by_cases h : i = j
      · exact ae_of_all _ fun x h' => absurd h h'
      · filter_upwards [key i j h] with x hx _ using hx
  filter_upwards [hall] with x hx
  by_cases h : ∃ i, Outer351 a R (A.sample.additional w x) i
  · obtain ⟨i0, h0⟩ := h
    refine ⟨(A.sample.bankIndex w x - B.sample.bankIndex w x) i0, fun i hi => ?_⟩
    by_cases e : i = i0
    · rw [e]
    · exact hx i i0 e hi h0
  · exact ⟨0, fun i hi => absurd ⟨i, hi⟩ h⟩

end IGBlueprint.Lib.N35_1
