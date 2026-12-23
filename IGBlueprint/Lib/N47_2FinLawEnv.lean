import IGBlueprint.Lib.N47_2FinLawDrw

/-!
# Node 47.2, step `LawStep`: the cells of the disc under a law of the field

`indep_via`: independence for finitely many indices, read through a field. `cells`: **if the law of the field at the tip is good, the cells
of the banks in the disc have the graph laws**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2Fin.Pie
open InteractingSLE.Sec7.Lemma725RefFull (dilField measurable_dilField dilField_apply)

/-! ### Independence -/

theorem indep_map {ι Ω Ω' β : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace β] {ν : Measure Ω} {S : Ω → Ω'}
    (hS : AEMeasurable S ν) {f : ι → Ω' → β} (hf : ∀ i, Measurable (f i)) (h : iIndepFun f (ν.map S)) : iIndepFun (fun i => f i ∘ S) ν := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro T B hB
  have h1 := h T hB
  have h2 : ∀ i ∈ T, MeasurableSet (f i ⁻¹' B i) := fun i hi => hf i (hB i hi)
  rw [Measure.map_apply_of_aemeasurable hS (Finset.measurableSet_biInter T h2)] at h1
  rw [show (⋂ i ∈ T, (f i ∘ S) ⁻¹' B i) = S ⁻¹' ⋂ i ∈ T, f i ⁻¹' B i by simp only [preimage_iInter]; rfl, h1]
  exact Finset.prod_congr rfl fun i hi => Measure.map_apply_of_aemeasurable hS (h2 i hi)

/-- **Independence for finitely many indices, read through a field.** -/
theorem indep_via {ι Ω Ω' β γ : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace β] [MeasurableSpace γ] [Nonempty γ] {ν : Measure Ω}
    {S : Ω → Ω'} (hS : AEMeasurable S ν) {f : ι → Ω → β} {n : ι → ℕ} (hn : Function.Injective n) {A : ι → Ω' → γ} (hA : ∀ i, Measurable (A i))
    {Ψ : ι → γ → β} (hΨ : ∀ i, Measurable (Ψ i)) (hf : ∀ i, f i =ᵐ[ν] Ψ i ∘ A i ∘ S)
    (h : ∀ (T : Finset ℕ) (a : ℕ → Ω' → γ), (∀ m ∈ T, ∃ i, n i = m ∧ a m = A i) → iIndepFun (fun m : T => a m) (ν.map S)) : iIndepFun f ν := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty γ›
  rw [iIndepFun_iff_finset]
  intro s
  set a : ℕ → Ω' → γ := Function.extend n A fun _ _ => x₀ with ha
  have ha' : ∀ i, a (n i) = A i := fun i => hn.extend_apply _ _ _
  have h1 := h (s.image n) a fun m hm => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hm
    exact ⟨i, rfl, ha' i⟩
  have h2 := h1.precomp (g := fun i : s => (⟨n i, Finset.mem_image_of_mem _ i.2⟩ : (s.image n : Finset ℕ)))
    fun i j e => Subtype.ext (hn (congrArg Subtype.val e))
  have h3 : iIndepFun (fun i : s => A i) (ν.map S) := by
    refine h2.congr fun i => ?_
    exact Eventually.of_forall fun ω => congrFun (ha' i) ω
  have h4 := indep_map hS (fun i : s => (hΨ i).comp (hA i)) (h3.comp (fun i : s => Ψ i) fun i => hΨ i)
  exact h4.congr fun i => (hf i).symm

/-! ### The cells -/

variable {d : Candidate} {u : ℂ} {f : SphereMap} {q : Curve} {Z : BankPair} {Y : Curve} {l : ℂ → ℝ}
  {K : ℝ} {p : Word × ℝ} {w : Word} {ν : Measure HField} {S : HField → HField} {X : HField → Curve}

/-- The samples `g` with one slit and one pair of walks: `S g` is the field at the tip, `X g` the cut. -/
structure Env (d : Candidate) (u : ℂ) (f : SphereMap) (q : Curve) (Z : BankPair) (l : ℂ → ℝ) (K : ℝ) (p : Word × ℝ) (w : Word)
    (ν : Measure HField) (S : HField → HField) (X : HField → Curve) : Prop where
  prob : IsProbabilityMeasure ν
  meas : AEMeasurable S ν
  good : GoodAt K p (Z .left) (Z .right) (ν.map S)
  ae : ∀ᵐ g ∂ν, Stp d u f q Z (out K p (S g)) l ∧ X g = (out K p (S g)).map (d.place u ∘ f) ∧
      (8 ≤ K → ∀ D ∈ gaps Z, closure D.U ⊆ (out K p (S g)).trace) ∧
      ∃ f' l', Far f' l' ∧ EqOn f' (localCoord f) H ∧ S g = coordField hWin f' l' (chi (dual K)) (slitField d K g)
  inh : ∃ E : Finset ℝ, ∀ t : ℝ, t ≠ 0 → t ∉ E → ∀ y, f (realPt t) = realPt y → realPt y ∉ q.trace →
      (tipB K p).value t = (w.outerSteps K).value (y + root d)

/-- **One cell.** -/
theorem Env.one (hE : Env d u f q Z l K p w ν S X) (h : Stp d u f q Z Y l) (hK : 4 < K) {C : Chamber}
    (hC : C ∈ (Z.projected (d.place u ∘ f)).disks) :
    ∃ (R : RoundCell) (n : ℕ) (c : Cod) (Ψ : HField → Curve × HField), Btw (Z .left) (Z .right) n ∧ Rel K p (Z .left) (Z .right) n c ∧
      c.cham ∈ gaps Z ∧ c.cham.image (d.place u ∘ f) = C ∧ pt (planeList n) ∈ c.cham.U ∧ Measurable Ψ ∧
      R.valid K w u (Z.projected (d.place u ∘ f)) C ∧ HasLawOn ν (fun g => R.actual K u C (X g) g) (paired K (R.b.innerWord K)) ∧
      (∀ᵐ g ∂ν, N47_2Fin.drawn R K u C (X g) g) ∧ (fun g => R.actual K u C (X g) g) =ᵐ[ν] Ψ ∘ c.act K ∘ S := by
  have := hE.prob
  rw [disks_eq (pre_map h.pre h.emb)] at hC
  obtain ⟨D, hD, rfl⟩ := hC
  obtain ⟨hm, hB, c, hc, rfl⟩ := h.exists_rel hE.good hD
  set n := sInf {i | pt (planeList i) ∈ c.cham.U} with hn
  obtain ⟨ρ, hρ, hunit⟩ := h.cell_unit hc hD
  obtain ⟨b, hbv, hb, hbo, hbi⟩ := h.cell_inherits hc hK hρ hE.inh
  obtain ⟨L, hL⟩ := exists_wide h.farx h.gx_cont
  set R := cellAt d u f L c ρ b with hR
  have hleg : (b.innerWord K).legal := (hbi L).2.1
  obtain ⟨⟨a1, a2⟩, a3⟩ := hE.good.law n hB c hc
  have hA : HasLawOn ν (fun g => c.act K (S g)) (c.v.field K) := ⟨hc.meas_act.comp_aemeasurable hE.meas, by
    rw [← a2]; exact (AEMeasurable.map_map_of_aemeasurable hc.meas_act.aemeasurable hE.meas).symm⟩
  have hF : ∀ᵐ g ∂ν, c.act K (S g) = dilField (inv_pos.2 hρ) (R.field K u g) := by
    filter_upwards [hE.ae] with g ⟨_, _, _, f', l', h1, h2, h3⟩
    exact h.cell_field hc hK hL hρ h1 h2 h3
  obtain ⟨b1, b2, b3⟩ := graph_dil hK hb hc.leg.1 hleg hρ (fun x _ _ _ => (hbv x).symm) hA hF
  have hdr := ae_of_ae_map hE.meas a3
  have key : ∀ᵐ g ∂ν, N47_2Fin.drawn R K u (c.cham.image (d.place u ∘ f)) (X g) g ∧
      R.actual K u (c.cham.image (d.place u ∘ f)) (X g) g = (jointGraph ((K, b.innerWord K), R.field K u g), R.field K u g) := by
    filter_upwards [hE.ae, b3, hdr] with g ⟨h1, h2, h3, _⟩ ⟨h4, h5⟩ h6
    obtain ⟨h7, h8⟩ := h1.cell_piece (L := L) (b := b) hc hD hρ h2 h6 h4 h5
    exact ⟨⟨h7, fun h8 => h1.cell_full hc hD h2 (h3 h8 _ hD)⟩, Prod.ext h8 rfl⟩
  have mJ : Measurable fun g : HField => (jointGraph ((K, b.innerWord K), dilField hρ g), dilField hρ g) :=
    ((meas_joint (K := K) _).comp (measurable_dilField hρ)).prodMk (measurable_dilField hρ)
  refine ⟨R, n, c, _, hB, hc, hD, rfl, hm, mJ, ⟨h.cell_fits hc hD hρ, hunit L b, h.cell_pins hc hL hρ, hbi L⟩, ⟨b2.1.congr ?_, ?_⟩,
    key.mono fun g hg => hg.1, ?_⟩
  · exact key.mono fun g hg => hg.2.symm
  · rw [Measure.map_congr (key.mono fun g hg => hg.2)]; exact b2.2
  · filter_upwards [key, hF] with g h1 h2
    refine h1.2.trans ?_
    show _ = (jointGraph ((K, b.innerWord K), dilField hρ (c.act K (S g))), dilField hρ (c.act K (S g)))
    rw [h2, dil_back hρ]

/-- **The cells of the banks in the disc.** -/
theorem Env.cells (hE : Env d u f q Z l K p w ν S X) (h : Stp d u f q Z Y l) (hK : 4 < K) :
    N47_2Fin.componentGraphs K w u (Z.projected (d.place u ∘ f)) X ν := by
  classical
  have := hE.prob
  choose R n c Ψ e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 using fun (C : (Z.projected (d.place u ∘ f)).disks) => hE.one h hK C.2
  have hn : Function.Injective n := fun C C' e => by
    have h1 : (c C).cham = (c C').cham := by
      by_contra hne
      exact disjoint_left.1 (h.pre.apart _ (e3 C) _ (e3 C') hne) (e5 C) (e ▸ e5 C')
    exact Subtype.ext (by rw [← e4 C, ← e4 C', h1])
  have : Countable (Z.projected (d.place u ∘ f)).disks := hn.countable
  set R' : Chamber → RoundCell := fun C => if hC : C ∈ (Z.projected (d.place u ∘ f)).disks then R ⟨C, hC⟩ else ⟨id, fun _ _ => 0, ⟨fun _ => 0, ∅⟩⟩
    with hR'
  have hRe : ∀ C : (Z.projected (d.place u ∘ f)).disks, R' C = R C := fun C => dite_eq_left C.2
  refine ⟨R', fun C hC => ?_, ?_, ?_⟩
  · rw [hRe ⟨C, hC⟩]; exact ⟨e7 ⟨C, hC⟩, e8 ⟨C, hC⟩⟩
  · filter_upwards [ae_all_iff.2 e9] with g hg C hC
    rw [hRe ⟨C, hC⟩]; exact hg ⟨C, hC⟩
  · have key : iIndepFun (fun C : (Z.projected (d.place u ∘ f)).disks => fun g => (R C).actual K u C.1 (X g) g) ν := by
      refine indep_via hE.meas hn (A := fun C => (c C).act K) (fun C => (e2 C).meas_act) e6 e10 fun T a ha => ?_
      have h1 : ∀ m, ∃ x : Cod, m ∈ T → Rel K p (Z .left) (Z .right) m x ∧ a m = x.act K ∧ Btw (Z .left) (Z .right) m := fun m => by
        by_cases hm : m ∈ T
        · obtain ⟨C, rfl, h2⟩ := ha m hm
          exact ⟨c C, fun _ => ⟨e2 C, h2, e1 C⟩⟩
        · by_cases hT : T.Nonempty
          · obtain ⟨m', hm'⟩ := hT
            obtain ⟨C, -, -⟩ := ha m' hm'
            exact ⟨c C, fun h => absurd h hm⟩
          · exact ⟨((ContinuousMap.const _ pole, 0), (0, 0), Word.bare, (0, (0, 0, 0, 0))), fun h => absurd h hm⟩
      choose x hx using h1
      refine (hE.good.ind T (fun m hm => (hx m hm).2.2) x fun m hm => (hx m hm).1).congr fun m => ?_
      exact Eventually.of_forall fun ω => (congrFun (hx m m.2).2.1 ω).symm
    refine key.congr fun C => Eventually.of_forall fun g => ?_
    show _ = (R' C).actual K u C.1 (X g) g
    rw [hRe C]

end IGBlueprint.Lib.N47_2FinLaw
