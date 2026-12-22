import IGBlueprint.Lib.N30_5FinMixRun
import IGBlueprint.Lib.N30_5FinMovGeo
import IGBlueprint.Lib.N30_5FinRan

/-!
# Node 30.5, `RelMixed`: the replay run and its components

`stage_same`: two pieces of a mixed run in one component are in one component of all late stages. `rR`: the replay run, first
the complete rays up to their exits number `K`, then the finite requests. `replay_same`, `same_replay`: its components are
those of the stages.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N30_5FinMix

open IGBlueprint IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_5Fin IGBlueprint.Lib.N30_5FinFam IGBlueprint.Lib.N30_5FinMov

variable {n m : ℕ} {Ω : Type} {d : Survey n} {r : SurveyRun d m Ω} {x : Ω}

/-- The pieces are relatively closed. -/
def Clo (r : SurveyRun d m Ω) (x : Ω) : Prop :=
  ∀ i, points d.b.U ∩ closure (r.pieces x i) ⊆ r.pieces x i

theorem ae_clo [MeasurableSpace Ω] {P : Measure Ω} (hs : d.samples P r.h r.γ) : ∀ᵐ x ∂P, Smp r x → x ∈ esc r → Clo r x := by
  filter_upwards [rangeLocal d P r.h r.γ hs] with x h2 H h3 i
  by_cases hi : r.active x i
  · by_cases hf : (r.s x i).atCut = .full
    · rw [piece_full hf]
      exact range_closed fun L hL hc => h2 _ (h3.imp id fun h => h i hf) L hL hc
    · rw [← stage_cut hf 0]
      exact inter_subset_right.trans (stage_cpt H 0 i).isClosed.closure_subset
  · rw [piece_off hi, closure_empty, inter_empty]

theorem piece_sub' (H : Smp r x) (i : Fin m) : r.pieces x i ⊆ points d.b.U := by
  by_cases hi : r.active x i
  · rw [piece_eq hi]; exact seen_sub (H.rg _) (H.seeds _) (H.val i)
  · rw [piece_off hi]; exact empty_subset _

/-- A point of a piece is a point of all late stages. -/
theorem piece_stage (H : Smp r x) {i : Fin m} {y : ℂ} (hy : y ∈ r.pieces x i) : ∃ K₀, ∀ K ≥ K₀, y ∈ r.stages x K i := by
  by_cases hf : (r.s x i).atCut = .full
  · rw [piece_full hf] at hy
    obtain ⟨K₀, hK⟩ := mem_iUnion.1 hy
    refine ⟨K₀, fun K h => ?_⟩
    rw [stage_full hf]; exact geo_mono (H.rg _) h hK
  · exact ⟨0, fun K _ => by rwa [stage_cut hf]⟩

/-- **Two pieces in one component are in one component of all late stages.** -/
theorem stage_same (H : Smp r x) (hc : Clo r x) {i j : Fin m} (h : r.sameComponent x i j) :
    ∃ K₀, ∀ K ≥ K₀, r.anchor x i ∈ connectedComponentIn (⋃ l, r.stages x K l) (r.anchor x j) := by
  obtain ⟨hi, hj, hs⟩ := h
  have mono : ∀ {K K' : ℕ}, K ≤ K' → (⋃ l, r.stages x K l) ⊆ ⋃ l, r.stages x K' l := fun h =>
    iUnion_mono fun l => stage_mono H l h
  suffices key : ∃ K, r.anchor x i ∈ connectedComponentIn (⋃ l, r.stages x K l) (r.anchor x j) by
    obtain ⟨K₀, h⟩ := key
    exact ⟨K₀, fun K hK => connectedComponentIn_mono _ (mono hK) h⟩
  let I : Set (Fin m) := {a | ∃ K, r.anchor x a ∈ connectedComponentIn (⋃ l, r.stages x K l) (r.anchor x j)}
  have hanc : ∀ {a}, r.active x a → ∀ K, r.anchor x a ∈ r.stages x K a := fun ha K => (stage_geom H ha K).2.2.1
  by_contra hn
  have hiI : i ∉ I := hn
  have hjI : j ∈ I := ⟨0, mem_connectedComponentIn (mem_iUnion.2 ⟨j, hanc hj 0⟩)⟩
  have hX : IsClosed (⋃ a ∈ I, closure (r.pieces x a)) := I.toFinite.isClosed_biUnion fun a _ => isClosed_closure
  have hY : IsClosed (⋃ a ∈ Iᶜ, closure (r.pieces x a)) := Iᶜ.toFinite.isClosed_biUnion fun a _ => isClosed_closure
  have hsub : connectedComponentIn (⋃ a, r.pieces x a) (r.anchor x j) ⊆
      (⋃ a ∈ I, closure (r.pieces x a)) ∪ ⋃ a ∈ Iᶜ, closure (r.pieces x a) := by
    intro y hy
    obtain ⟨a, ha⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hy)
    by_cases haI : a ∈ I
    · exact Or.inl (mem_biUnion haI (subset_closure ha))
    · exact Or.inr (mem_biUnion (show a ∈ Iᶜ from haI) (subset_closure ha))
  obtain ⟨y, hyS, hyX, hyY⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn _ _ hX hY hsub
    ⟨_, mem_connectedComponentIn (mem_iUnion.2 ⟨j, anchor_mem H hj⟩), mem_biUnion hjI (subset_closure (anchor_mem H hj))⟩
    ⟨_, hs, mem_biUnion (show i ∈ Iᶜ from hiI) (subset_closure (anchor_mem H hi))⟩
  obtain ⟨c, hcy⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hyS)
  have hyU : y ∈ points d.b.U := piece_sub' H c hcy
  obtain ⟨a, haI, ha⟩ := mem_iUnion₂.1 hyX
  obtain ⟨b, hbI, hb⟩ := mem_iUnion₂.1 hyY
  have ha := hc a ⟨hyU, ha⟩
  have hb := hc b ⟨hyU, hb⟩
  have hact : ∀ {a}, y ∈ r.pieces x a → r.active x a := fun {a} h => by
    by_contra hn; rw [piece_off hn] at h; exact h
  obtain ⟨K₁, h1⟩ := piece_stage H ha
  obtain ⟨K₂, h2⟩ := piece_stage H hb
  obtain ⟨K₃, h3⟩ := haI
  refine hbI ⟨max K₃ (max K₁ K₂), ?_⟩
  set K := max K₃ (max K₁ K₂)
  have e1 := connectedComponentIn_mono (r.anchor x j) (mono (le_max_left K₃ (max K₁ K₂))) h3
  have join : ∀ {a}, r.active x a → y ∈ r.stages x K a →
      y ∈ connectedComponentIn (⋃ l, r.stages x K l) (r.anchor x a) := fun {a} ha hya =>
    (stage_geom H ha K).2.1.isPreconnected.subset_connectedComponentIn (hanc ha K) (subset_iUnion (r.stages x K) a) hya
  have e2 := join (hact ha) (h1 K ((le_max_left _ _).trans (le_max_right _ _)))
  have e3 := join (hact hb) (h2 K ((le_max_right _ _).trans (le_max_right _ _)))
  rw [connectedComponentIn_eq e1, connectedComponentIn_eq e2, ← connectedComponentIn_eq e3]
  exact mem_connectedComponentIn (mem_iUnion.2 ⟨b, hanc (hact hb) K⟩)

/-! ### Scenarios and the replay run -/

/-- The kind of a request. -/
def kn : RayCut → Fin 3
  | .seed => 0
  | .cut _ => 1
  | .full => 2

theorem kn_seed {c : RayCut} : kn c = 0 ↔ c = .seed := by cases c <;> simp [kn]
theorem kn_cut {c : RayCut} : kn c = 1 ↔ c = .cut (N30_2Meas.tcv c) := by cases c <;> simp [kn, N30_2Meas.tcv]
theorem kn_full {c : RayCut} : kn c = 2 ↔ c = .full := by cases c <;> simp [kn]

variable (lab : Fin m → Fin n) (kd : Fin m → Fin 3)

/-- The labels of the complete requests. -/
def Lf : Finset (Fin n) := (Finset.univ.filter fun j => kd j = 2).image lab

theorem mem_Lf {l : Fin n} : l ∈ Lf lab kd ↔ ∃ j, kd j = 2 ∧ lab j = l := by simp [Lf]

theorem lab_mem {j : Fin m} (h : kd j = 2) : lab j ∈ Lf lab kd := (mem_Lf lab kd).2 ⟨j, h, rfl⟩

/-- The finite requests with the times `t`; the complete requests are replaced by seeds. -/
def rq (t : Fin m → ℝ) (j : Fin m) : Request n := ⟨lab j, if kd j = 1 then .cut (t j) else .seed, false⟩

/-- **The replay run.** -/
def rR (h : Ω → Fld d.b.U) (γ : Ω → Fin n → Ray) (K : ℕ) (t : Ω → Fin m → ℝ) : SurveyRun d ((Lf lab kd).card + m) Ω :=
  ⟨h, γ, fun x => Fin.append ((rA (d := d) (Lf lab kd) h γ K).s x) (rq lab kd (t x))⟩

/-- The number of a request in the replay run. -/
def io (i : Fin m) : Fin ((Lf lab kd).card + m) :=
  if h : kd i = 2 then Fin.castAdd m (nu _ (lab_mem lab kd h)) else Fin.natAdd _ i

variable {lab kd} {K : ℕ} {t : Ω → Fin m → ℝ}

theorem rR_left (i : Fin (Lf lab kd).card) : (rR (d := d) lab kd r.h r.γ K t).s x (Fin.castAdd m i) =
    ⟨en (Lf lab kd) i, .cut (et d (r.γ x) (en (Lf lab kd) i) K), false⟩ := Fin.append_left _ _ _

theorem rR_right (i : Fin m) : (rR (d := d) lab kd r.h r.γ K t).s x (Fin.natAdd _ i) = rq lab kd (t x) i :=
  Fin.append_right _ _ _

theorem rR_full {i : Fin m} (h : kd i = 2) : (rR (d := d) lab kd r.h r.γ K t).s x (io lab kd i) =
    ⟨lab i, .cut (et d (r.γ x) (lab i) K), false⟩ := by
  unfold io; rw [dite_eq_left h, rR_left, en_nu]

theorem rR_fin {i : Fin m} (h : kd i ≠ 2) : (rR (d := d) lab kd r.h r.γ K t).s x (io lab kd i) = rq lab kd (t x) i := by
  unfold io; rw [dite_eq_right h, rR_right]

/-- The labels and the kinds of the requests are the given ones, and the finite requests have the times `t`. -/
structure Pat (r : SurveyRun d m Ω) (lab : Fin m → Fin n) (kd : Fin m → Fin 3) (t : Ω → Fin m → ℝ) (x : Ω) : Prop where
  hl : ∀ j, (r.s x j).label = lab j
  hk : ∀ j, kn (r.s x j).atCut = kd j
  ht : ∀ j, kd j = 1 → N30_2Meas.tcv (r.s x j).atCut = t x j

theorem Pat.cut (H : Pat r lab kd t x) {j : Fin m} (h : kd j = 1) : (r.s x j).atCut = .cut (t x j) := by
  rw [← H.ht j h]; exact kn_cut.1 ((H.hk j).trans h)

theorem Pat.act (H : Pat r lab kd t x) (i : Fin m) :
    (rR (d := d) lab kd r.h r.γ K t).active x (io lab kd i) ↔ r.active x i := by
  unfold SurveyRun.active
  by_cases h2 : kd i = 2
  · rw [rR_full h2, kn_full.1 ((H.hk i).trans h2)]; simp
  · rw [rR_fin h2]
    by_cases h1 : kd i = 1
    · rw [H.cut h1]; simp [rq, h1]
    · have h0 : kd i = 0 := by omega
      rw [kn_seed.1 ((H.hk i).trans h0)]; simp [rq, h1]

theorem Pat.anc (H : Pat r lab kd t x) (i : Fin m) :
    (rR (d := d) lab kd r.h r.γ K t).anchor x (io lab kd i) = r.anchor x i := by
  unfold SurveyRun.anchor
  rw [H.hl i]
  by_cases h2 : kd i = 2
  · rw [rR_full h2]
  · rw [rR_fin h2]; rfl

/-- The pieces of the replay run are the stages of the pieces. -/
theorem Pat.union (H : Pat r lab kd t x) (hg : Smp r x) :
    ⋃ l, (rR (d := d) lab kd r.h r.γ K t).pieces x l = ⋃ l, r.stages x K l := by
  have hf : ∀ {i}, kd i = 2 → r.stages x K i =
      (RayCut.cut (et d (r.γ x) (lab i) K)).pointsSeen d.b.U (d.z (lab i)) (r.γ x (lab i)) := fun {i} h => by
    rw [stage_full (kn_full.1 ((H.hk i).trans h)), geo_eq (hg.rg _), H.hl i]; rfl
  have hc : ∀ i, kd i ≠ 2 → r.stages x K i = (rR (d := d) lab kd r.h r.γ K t).pieces x (Fin.natAdd _ i) := fun i h => by
    have h3 : (r.s x i).atCut ≠ .full := fun h' => h ((H.hk i).symm.trans (kn_full.2 h'))
    rw [stage_cut h3]
    unfold SurveyRun.pieces SurveyRun.active Request.seen
    rw [rR_right, H.hl i]
    by_cases h1 : kd i = 1
    · rw [H.cut h1]; simp [rq, h1, rR]
    · have h0 : kd i = 0 := by omega
      rw [kn_seed.1 ((H.hk i).trans h0)]; simp [rq, h1]
  have hl : ∀ i, (rR (d := d) lab kd r.h r.γ K t).pieces x (Fin.castAdd m i) =
      (RayCut.cut (et d (r.γ x) (en _ i) K)).pointsSeen d.b.U (d.z (en _ i)) (r.γ x (en _ i)) := fun i => by
    unfold SurveyRun.pieces SurveyRun.active Request.seen
    rw [rR_left]; simp [rR]
  refine subset_antisymm (iUnion_subset fun l => ?_) (iUnion_subset fun i => ?_)
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · obtain ⟨j, h1, h2⟩ := (mem_Lf lab kd).1 (en_mem _ i)
      rw [hl, ← h2, ← hf h1]
      exact subset_iUnion (r.stages x K) j
    · by_cases h2 : kd i = 2
      · have : (rR (d := d) lab kd r.h r.γ K t).pieces x (Fin.natAdd _ i) = ∅ := by
          unfold SurveyRun.pieces SurveyRun.active
          rw [rR_right]; simp [rq, h2]
        rw [this]; exact empty_subset _
      · rw [← hc i h2]; exact subset_iUnion (r.stages x K) i
  · by_cases h2 : kd i = 2
    · rw [hf h2]
      have := hl (nu _ (lab_mem lab kd h2))
      rw [en_nu] at this
      rw [← this]
      exact subset_iUnion ((rR (d := d) lab kd r.h r.γ K t).pieces x) _
    · rw [hc i h2]; exact subset_iUnion ((rR (d := d) lab kd r.h r.γ K t).pieces x) _

/-- **Components of the replay run are components.** -/
theorem replay_same (H : Pat r lab kd t x) (hg : Smp r x) {i j : Fin m}
    (h : (rR (d := d) lab kd r.h r.γ K t).sameComponent x (io lab kd i) (io lab kd j)) : r.sameComponent x i j := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [H.anc, H.anc, H.union hg] at h3
  exact ⟨(H.act i).1 h1, (H.act j).1 h2, connectedComponentIn_mono _ (iUnion_mono fun l => stage_sub K l) h3⟩

/-- **Components are components of the late replay runs.** -/
theorem same_replay (hg : Smp r x) (hc : Clo r x) {i j : Fin m} (h : r.sameComponent x i j) : ∃ K₀, ∀ K ≥ K₀,
    ∀ (lab : Fin m → Fin n) (kd : Fin m → Fin 3) (t : Ω → Fin m → ℝ), Pat r lab kd t x →
      (rR (d := d) lab kd r.h r.γ K t).sameComponent x (io lab kd i) (io lab kd j) := by
  obtain ⟨K₀, hK⟩ := stage_same hg hc h
  refine ⟨K₀, fun K h1 lab kd t H => ⟨(H.act i).2 h.1, (H.act j).2 h.2.1, ?_⟩⟩
  rw [H.anc, H.anc, H.union hg]
  exact hK K h1

end IGBlueprint.Lib.N30_5FinMix
