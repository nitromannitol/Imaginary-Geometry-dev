import IGBlueprint.Lib.N72_4FinFib
import IGBlueprint.Lib.N72_2FinFoY
import IGBlueprint.Lib.N72_3FinRun
import IGBlueprint.Lib.N72_3FinMir

/-!
# Node 72.4: the code of a record, the collision time, the fusion

* `encR`: a measurable code of a record; it is injective on records with continuous paths, and it determines the word.
* `recordStop_T`: the collision time is known from the stopped path.
* `sees_fused`: at a fused word the law of the pair is, up to the marks, the law `one`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Rec rad T hK0 prob_rad marked_ordered ae_all Used72_2 meets obs_meets meets_iff Sol)
open IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N21_3 (Cset)
open IGBlueprint.Lib.N35_2Fin (Cls Good exists_cls ae_good visitStop recordStop_visitStop visitStop_le_iff exists_retr kernel_retr one_legal)

/-! ### The code -/

abbrev CC := ℝ × ℕ × (ℕ → ℝ × ℝ × ℤ)

def ccode (d : CircleWord) : CC := (d.w, d.data.length, fun i => d.data.getD i (0, 0, 0))

theorem ccode_inj : Function.Injective ccode := by
  rintro ⟨w, l⟩ ⟨w', l'⟩ h
  obtain ⟨h1, h2, h3⟩ := (by simpa [ccode] using h : w = w' ∧ l.length = l'.length ∧ _)
  subst h1; congr 1
  refine List.ext_getElem h2 fun n a b => ?_
  have := congrFun (show (fun i => l.getD i (0, 0, 0)) = fun i => l'.getD i (0, 0, 0) from (congrArg (fun c : CC => c.2.2) h)) n
  simpa [List.getD_eq_getElem?_getD, a, b] using this

theorem measurable_data (i : ℕ) : Measurable fun d : CircleWord => d.data[i]? := by
  have h : Measurable fun d : CircleWord => d.data := measurable_snd.comp (comap_measurable _)
  have h2 : Measurable fun l : List (ℝ × ℝ × ℤ) => fun i : ℕ => l[i]? := comap_measurable _
  exact (measurable_pi_apply i).comp (h2.comp h)

theorem measurable_w : Measurable fun d : CircleWord => d.w := measurable_fst.comp (comap_measurable _)

theorem meas_none {α : Type} [MeasurableSpace α] : MeasurableSet ({none} : Set (Option α)) :=
  MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)

theorem measurable_len : Measurable fun d : CircleWord => d.data.length := by
  have hle : ∀ n, MeasurableSet {d : CircleWord | d.data.length ≤ n} := fun n => by
    have e : {d : CircleWord | d.data.length ≤ n} = (fun d : CircleWord => d.data[n]?) ⁻¹' {none} := by
      ext d; simp
    rw [e]
    exact measurable_data n meas_none
  refine measurable_of_Iic fun n => hle n

theorem measurable_getD {α : Type} [MeasurableSpace α] (d : α) : Measurable fun o : Option α => o.getD d := by
  intro A hA
  have e : (fun o : Option α => o.getD d) ⁻¹' A = some '' A ∪ {o | o = none ∧ d ∈ A} := by
    ext o
    cases o <;> simp
  rw [e]
  refine MeasurableSet.union (MeasurableSpace.measurableSet_generateFrom
    (mem_insert_of_mem _ ⟨A, hA, rfl⟩)) ?_
  by_cases hd : d ∈ A
  · have e2 : {o : Option α | o = none ∧ d ∈ A} = {none} := by ext o; simp [hd]
    rw [e2]; exact meas_none
  · have e2 : {o : Option α | o = none ∧ d ∈ A} = ∅ := by ext o; simp [hd]
    rw [e2]; exact MeasurableSet.empty

theorem measurable_ccode : Measurable ccode := by
  refine measurable_w.prodMk (measurable_len.prodMk (Measurable.of_eval fun i => ?_))
  have e : (fun d : CircleWord => (ccode d).2.2 i) = fun d => (d.data[i]?).getD (0, 0, 0) := by
    funext d; exact List.getD_eq_getElem?_getD ..
  exact e ▸ (measurable_getD (0, 0, 0)).comp (measurable_data i)

/-- The path of a record. -/
def recP (ρ : Rec) : Radial := ⟨ρ.2.1.1, ρ.2.1.2.1, ρ.2.1.2.2⟩

theorem measurable_encP : Measurable fun ρ : Rec => encodeRadial (recP ρ) := by
  have h : Measurable fun ρ : Rec => ρ.2.1 := measurable_fst.comp measurable_snd
  exact (OneStrong.measurable_enc.comp (measurable_fst.comp h)).prodMk ((Measurable.of_eval fun i =>
    OneStrong.measurable_enc.comp ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp h)))).prodMk (measurable_snd.comp (measurable_snd.comp h)))

def encR (ρ : Rec) : ℝ≥0 × RadialCode × CC := (ρ.1, encodeRadial (recP ρ), ccode ρ.2.2)

theorem measurable_encR : Measurable encR :=
  measurable_fst.prodMk (measurable_encP.prodMk (measurable_ccode.comp (measurable_snd.comp measurable_snd)))

theorem encR_word {ρ ρ' : Rec} (h : encR ρ = encR ρ') : ρ.2.2 = ρ'.2.2 := ccode_inj (congrArg (fun c => c.2.2) h)

theorem encR_inj {ρ ρ' : Rec} (h1 : recP ρ ∈ Cset) (h2 : recP ρ' ∈ Cset) (h : encR ρ = encR ρ') : ρ = ρ' := by
  have a1 : ρ.1 = ρ'.1 := congrArg (fun c => c.1) h
  have a2 : recP ρ = recP ρ' := by
    rw [← decodeRadial_encode h1, ← decodeRadial_encode h2]
    exact congrArg (fun c => decodeRadial c.2.1) h
  have a3 := encR_word h
  obtain ⟨s, ⟨W, V, l⟩, d⟩ := ρ
  obtain ⟨s', ⟨W', V', l'⟩, d'⟩ := ρ'
  simp only [recP, Radial.mk.injEq] at a1 a2 a3
  obtain ⟨rfl, rfl, rfl⟩ := a2
  subst a1 a3; rfl

variable {p : ConeProfile}

/-! ### The collision time -/

theorem ae_goodW (hp : Fit p) : ∃ ε, 0 < ε ∧ Cls (markedWord p) ε (markedWord p) ∧ ∀ᵐ r ∂rad p, Good (markedWord p) ε p.K (-p.b / Real.sqrt p.K) r := by
  obtain ⟨ε, hε, h⟩ := exists_cls (N72_2Fin.marked_legal hp.1 (N72_3Fin.low hp))
  exact ⟨ε, hε, h, (ae_good (hK0 hp) hε h).mono fun _ h => h.1⟩

/-- **The collision time is known from the stopped path.** -/
theorem recordStop_T (h72 : Used72_2) (hp : Fit p) : RecordStop (rad p) Radial.past (T p) := by
  have h0 := ae_all h72 hp
  have hn : ∀ n : ℕ, RecordStop (rad p) Radial.past (visitStop (meets p) 0 0 n) := fun n =>
    recordStop_visitStop (obs_meets p) (h0.mono fun r h => h.1.meets_cont) 0 zero_le
  refine ⟨aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hn n).1) ?_, fun t => ?_⟩
  · filter_upwards [h0] with r ⟨hs, hd⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (T p r)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (hs.visit_eq hd.fuse (hn.trans (by exact_mod_cast hm))).symm
  · obtain ⟨n, h1⟩ := exists_nat_gt t
    obtain ⟨B, hB, h2⟩ := (hn n).2 t
    refine ⟨B, hB, ?_⟩
    filter_upwards [h0, h2] with r ⟨hs, hd⟩ h3
    rw [← h3]
    show T p r ≤ t ↔ visitStop (meets p) 0 0 n r ≤ t
    rw [visitStop_le_iff hs.meets_cont h1]
    obtain ⟨-, a1, a2⟩ := hs.first hd.fuse
    exact ⟨fun h => ⟨_, ⟨zero_le, h⟩, meets_iff.2 a1⟩, fun ⟨u, hu, h⟩ => (a2 u (meets_iff.1 h)).trans hu.2⟩

/-- **The pair after the collision given the stopped record.** -/
theorem given_fut (h72 : Used72_2) (hp : Fit p) : Given (markedLaw p) (rcd p) (fut p) (fun z => diskK p.K (-p.b) p.C z.2.2) := by
  obtain ⟨M, h⟩ := N35_2Fin.exists_data (N35_2Fin.diskK_spec p.K (-p.b) p.C (hK0 hp)) (marked_ordered hp.1) ((ae_all h72 hp).mono fun r h => h.1.life)
  have h1 := h.given _ (recordStop_T h72 hp)
  have e : (markedWord p).strength p.K = p.circular.strength p.K := by
    unfold CircleWord.strength
    rw [N72_3Fin.total_marked, N72_2Fin.Fo.circ_total]
  rw [e] at h1
  exact h1

/-! ### The fusion -/

theorem const_eq (p : ConeProfile) : (markedWord p).fusedConstant p.K p.C = p.C := by
  have h : ∀ i, (markedWord p).offset i = 0 := fun i => by
    have : (markedWord p).turns i = 0 := by
      have := N72_2Fin.marked_mem (p := p) (List.get_mem (markedWord p).data i)
      unfold CircleWord.turns
      rcases this with h | h | h
      · rw [h]
      · simp only [ConeProfile.circular, List.mem_append, List.mem_map, List.mem_singleton] at h
        rcases h with (⟨a, -, h⟩ | h) | ⟨a, -, h⟩
        · rw [← h]
        · rw [h]
        · rw [← h]
      · rw [h]
    unfold CircleWord.offset; rw [this]; simp
  unfold CircleWord.fusedConstant; simp [h]

/-- **At a fused word the law of the pair is the law `one`, up to the marks.** -/
theorem sees_fused (hp : Fit p) {ε : ℝ} {d : CircleWord} (hd : Cls (markedWord p) ε d) (h0 : ∀ i, d.gap i = 0) (hc : ∀ᵐ u ∂diskK p.K (-p.b) p.C d, u.1.life = ⊤ ∧ u.1 ∈ Cset)
    {A : DiskPair → Prop} (hA : ∀ᵐ u ∂one p d.w, A u) : ∀ᵐ u ∂diskK p.K (-p.b) p.C d, Sees A u := by
  have hl : -2 < (markedWord p).total := by rw [N72_3Fin.total_marked]; exact N72_3Fin.low hp
  obtain ⟨F, hF, hFf, hFr⟩ := exists_retr (a := markedWord p) (hK0 hp) (-p.b / Real.sqrt p.K) hl
  have h := kernel_retr (C := p.C) (hK0 hp) hl hd h0 hF hFf
  rw [const_eq, N72_3Fin.total_marked] at h
  unfold one at hA
  rw [h] at hA
  filter_upwards [ae_of_ae_map ((hF.comp measurable_fst).prodMk measurable_snd).aemeasurable hA, hc] with u h1 h2
  obtain ⟨a1, a2, -⟩ := hFr _ h2.2
  exact ⟨(F u.1, u.2), a1, a2.trans h2.1.symm, rfl, h1⟩

end IGBlueprint.Lib.N72_4Fin
