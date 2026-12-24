import IGBlueprint.Lib.P6bDomain
import IGBlueprint.Lib.N35_1Joined
import Batteries.Tactic.OpenPrivate

/-!
One integer for all escaping labels of a domain.  Two labels are explored up to their exits from
one compact exit window, where their lines meet; node 30.4 reads the difference of their integer
coordinates from the geometry of the record.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.P6b

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2FinG
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N35_1

open private noLift_reader tmJ rqJ entJ ztJ indJ measurable_rqJ measurable_entJ meas_pair
  meas_single measurable_ztJ measurable_indJ entJ_cut indJ_eq tmJ_eq front_endTime
  connected_of_meet psiJ entry_eq_psi from IGBlueprint.Lib.N35_1Joined

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {a : ℂ} {m : ℂ → ℝ}
  {θ : ℝ} {w zs : ℕ → ℂ} {A B : View U a Ω}

/-! ### The survey of two labels -/

/-- The reading of the difference of two integer coordinates from the geometry of the record. -/
private theorem survey (h3 : ExitsStmt) {S₀ : TreeSample U Ω} {z' : ℕ → ℂ} (hU : U ≠ ⊤)
    (hv : S₀.valid P m 2 θ z' w)
    (hI : IndependentOver P S₀.field S₀.extra)
    (sel : Fin 2 → ℕ) (hsel : Function.Injective sel) (n : ℕ) :
    ∃ F : Reports 2 → (Fin 2 → Fin 2 → Option ℤ), Measurable F ∧ ∀ᵐ x ∂P,
      let c := fun k => w (sel k)
      let g := fun k => S₀.extra x (sel k)
      (F (ztJ U c n g) 0 1 = none ∨
        F (ztJ U c n g) 0 1 = some (indJ U c 0 g - indJ U c 1 g)) ∧
      (((Ray.geometry U (c 0) (g 0) n).finiteTrace ∩
          (Ray.geometry U (c 1) (g 1) n).finiteTrace).Nonempty →
        F (ztJ U c n g) 0 1 = some (indJ U c 0 g - indJ U c 1 g)) := by
  obtain ⟨-, -, -, hk, hf, hP, hlaw, hs⟩ := hv
  set c : Fin 2 → ℂ := fun k => w (sel k) with hc
  let b : Background := Background.proper U m
  let d : Survey 2 := ⟨b, Seed.flow 2 0 0, c, fun _ => θ⟩
  let γ : Ω → Fin 2 → Ray := fun x k => S₀.extra x (sel k)
  let r : SurveyRun d 2 Ω := ⟨S₀.field, γ, fun x k => rqJ U c n k (γ x)⟩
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
          unfold Request.origin; rw [ite_eq_right hU]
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
      rw [tmJ_eq (gfam_of_rg hx), N27_3K9.endTime_le_iff hw, hS, mem_ofPred_eq]
      unfold Request.report
      rw [List.getElem?_map, hget, Option.map_some, (Option.some_injective _).mem_set_image,
        mem_ofPred_eq]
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
      unfold Request.origin; rw [ite_eq_right hU]
    unfold SurveyRun.J
    rw [ite_eq_left hact, horig, sub_zero, indJ_eq hG]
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
      rw [ite_eq_left (hact k)]
      show (Ray.front U (c k) (γ x k) (tmJ U c n k (γ x))).finiteTrace = _
      rw [tmJ_eq hG, front_endTime (hg k)]
    have hex : ∀ k : Fin 2, IsPreconnected (Ray.geometry U (c k) (γ x k) n).finiteTrace ∧
        c k ∈ (Ray.geometry U (c k) (γ x k) n).finiteTrace := by
      intro k
      have h := (h3 U hU (c k) (γ x k) (hg k).ex (hg k).cons
        (fun i => (N28_2Fin.walks_of_rg (hg k)).geo i)).1 n
      exact ⟨h.2.2.1, h.2.2.2⟩
    refine ⟨hact 0, hact 1, ?_⟩
    show c 0 ∈ connectedComponentIn (⋃ l, r.pieces x l) (c 1)
    have e : r.pieces x = fun k => (Ray.geometry U (c k) (γ x k) n).finiteTrace := funext hpc
    rw [e]
    exact connected_of_meet (fun k => (hex k).1) (fun k => (hex k).2) hne
  rw [h01, ite_eq_left hsame]

/-! ### Two escaping branches meet at some level -/

private theorem meet (h3 : ExitsStmt) (hU : U ≠ ⊤) {p : Seed} {z₀ z₁ : ℂ} {g₀ g₁ : Ray}
    (h₀ : Rg p (around U z₀) g₀) (h₁ : Rg p (around U z₁) g₁)
    (hO : ∃ K : Set ℂ, IsCompact K ∧ K ⊆ dt U a ∧
      ∀ n, ∀ v ∈ (Ray.geometry U z₀ g₀ n).finiteTrace, v ≠ a ∧ push a v ∈ K)
    (hm : ∃ ρ : ℝ, ∀ v : ℂ, ρ < ‖v - a‖ →
      (v ∈ branch (Ray.geometry U z₀ g₀) ↔ v ∈ branch (Ray.geometry U z₁ g₁))) :
    ∃ n, ((Ray.geometry U z₀ g₀ n).finiteTrace ∩
      (Ray.geometry U z₁ g₁ n).finiteTrace).Nonempty := by
  have hw₀ := N28_2Fin.walks_of_rg h₀
  have ex₀ := h3 U hU z₀ g₀ h₀.ex h₀.cons hw₀.geo
  have ex₁ := h3 U hU z₁ g₁ h₁.ex h₁.cons
    (N28_2Fin.walks_of_rg h₁).geo
  obtain ⟨K₀, hK₀, hK₀dt, hO⟩ := hO
  obtain ⟨ρ, hρ⟩ := hm
  set top : ℝ := max ρ 1 with htop
  have htop0 : 0 < top := lt_of_lt_of_le one_pos (le_max_right _ _)
  set K : Set ℂ := (fun y => back a y - z₀) '' (K₀ ∩ {y | top⁻¹ ≤ ‖y‖}) with hKdef
  have hne : ∀ y : ℂ, top⁻¹ ≤ ‖y‖ → y ≠ 0 := fun y hy =>
    norm_pos_iff.1 (lt_of_lt_of_le (inv_pos.2 htop0) hy)
  have hK : IsCompact K := by
    refine (hK₀.inter_right (isClosed_le continuous_const continuous_norm)).image_of_continuousOn
      fun y hy => ?_
    have hb : ContinuousAt (back a) y :=
      continuousAt_const.add (continuousAt_inv₀ (hne y hy.2))
    exact (hb.sub continuousAt_const).continuousWithinAt
  have hKV : K ⊆ points (around U z₀) := by
    rintro u ⟨y, hy, rfl⟩
    rw [N25_6Fin.points_around hU]
    show back a y - z₀ + z₀ ∈ points U
    rw [sub_add_cancel]
    exact (hK₀dt hy.1).resolve_left (hne y hy.2)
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
  have hv := hO n _ hmem
  have hfar : ρ < ‖q + z₀ - a‖ := by
    by_contra hcon
    refine hout (hn ⟨push a (q + z₀), ⟨hv.2, ?_⟩, ?_⟩)
    · show top⁻¹ ≤ ‖(q + z₀ - a)⁻¹‖
      rw [norm_inv]
      exact inv_anti₀ (norm_pos_iff.2 (sub_ne_zero.2 hv.1))
        ((not_lt.1 hcon).trans (le_max_left _ _))
    · show back a (push a (q + z₀)) - z₀ = q
      rw [back_push, add_sub_cancel_right]
  have hb : q + z₀ ∈ branch (Ray.geometry U z₀ g₀) := mem_iUnion.2 ⟨n, hmem⟩
  obtain ⟨n', hn'⟩ := mem_iUnion.1 ((hρ _ hfar).1 hb)
  exact ⟨max n n', q + z₀, ex₀.2 (le_max_left _ _) hmem, ex₁.2 (le_max_right _ _) hn'⟩

/-! ### The theorem -/

/-- **One integer for all escaping labels.** -/
theorem joined (h3 : ExitsStmt) (h4 : MergeStmt) (d : Pair P m θ zs w A B) :
    ∀ᵐ x ∂P, ∃ j : ℤ, ∀ i, Esc U a (A.sample.additional w x) i →
      (A.sample.bankIndex w x - B.sample.bankIndex w x) i = j := by
  have hm := h4 d A d.l
  have hU : U ≠ ⊤ := fun h => d.dom.centre (h ▸ mem_univ a)
  have hvA := d.l.1
  have hvB := d.r.1
  obtain ⟨-, -, -, hk, hf, hP, hlaw, hs⟩ := d.l.1
  obtain ⟨-, -, -, -, -, -, -, hs'⟩ := d.r.1
  have hp : (Seed.flow 2 0 0).good := N26_1.flow_seed_good hk
  have key : ∀ i j : ℕ, i ≠ j → ∀ᵐ x ∂P,
      Esc U a (A.sample.additional w x) i → Esc U a (A.sample.additional w x) j →
      (A.sample.bankIndex w x - B.sample.bankIndex w x) i =
        (A.sample.bankIndex w x - B.sample.bankIndex w x) j := by
    intro i j hij
    set sel : Fin 2 → ℕ := ![i, j] with hseldef
    have hsel : Function.Injective sel := by
      intro u v h
      fin_cases u <;> fin_cases v <;> simp_all [eq_comm]
    set c : Fin 2 → ℂ := fun k => w (sel k) with hc
    choose F hF hFe using fun n => survey (m := m) (θ := θ) h3 (z' := zs) hU hvA d.indep sel hsel n
    choose T hT hTA hTB using fun (k : Fin 2) (n : ℕ) =>
      noLift_reader (b := Background.proper U m) hk hf hU (hs (sel k)) (hs' (sel k)) n
    let gA : Ω → Fin 2 → Ray := fun x k => A.sample.extra x (sel k)
    let gB : Ω → Fin 2 → Ray := fun x k => B.sample.extra x (sel k)
    set S : Set (Fin 2 → Ray) := {g | ∀ n, F n (ztJ U c n g) 0 1 = none ∨
      F n (ztJ U c n g) 0 1 = some (indJ U c 0 g - indJ U c 1 g)} with hS
    have hSm : MeasurableSet S := by
      have e : S = ⋂ n, ({g | F n (ztJ U c n g) 0 1 = none} ∪
          ⋃ q : ℤ, ({g | F n (ztJ U c n g) 0 1 = some q} ∩
            {g | indJ U c 0 g - indJ U c 1 g = q})) := by
        ext g
        simp only [hS, mem_ofPred_eq, mem_iInter, mem_union, mem_iUnion, mem_inter_iff]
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
      meet h3 hU (hgA 0) (hgA 1) hOi (hmx i j hOi hOj)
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
      Esc U a (A.sample.additional w x) i → Esc U a (A.sample.additional w x) j →
      (A.sample.bankIndex w x - B.sample.bankIndex w x) i =
        (A.sample.bankIndex w x - B.sample.bankIndex w x) j :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => by
      by_cases h : i = j
      · exact ae_of_all _ fun x h' => absurd h h'
      · filter_upwards [key i j h] with x hx _ using hx
  filter_upwards [hall] with x hx
  by_cases h : ∃ i, Esc U a (A.sample.additional w x) i
  · obtain ⟨i0, h0⟩ := h
    refine ⟨(A.sample.bankIndex w x - B.sample.bankIndex w x) i0, fun i hi => ?_⟩
    by_cases e : i = i0
    · rw [e]
    · exact hx i i0 e hi h0
  · exact ⟨0, fun i hi => absurd ⟨i, hi⟩ h⟩

end IGBlueprint.Lib.P6b
