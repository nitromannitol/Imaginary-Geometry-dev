import IGBlueprint.Lib.N57_2FinFib
import IGBlueprint.Lib.N57_2FinTwl
import IGBlueprint.Lib.CurveBorel

/-!
# Node 57.2: the law of the cells on a fibre of the banks

`limit`: if the laws `N n g` average to the law `μ` on the fibre of the banks `z`, and the later field has under them the law of the plain cells, then the
cells of `z` have under `μ` all properties of `coverGraphs`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N49_2Fin (RR JR FineR cr tl ix lvl ul gq)
open IGBlueprint.Lib.N49_1Fin (RT Cu)
open IGBlueprint.Lib.N27_5FinLR (mapOn mapOn_eq measurable_mapOn)

variable {K : ℝ} {s : Side} {v : ℂ} {z : BankPair}

theorem disks_count {Z : BankPair} {X : Curve} (h : Pre Z Z.disks X) : Z.disks.Countable :=
  haveI : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  Set.PairwiseDisjoint.countable_of_isOpen (s := fun C : Chamber => C.U) (fun C hC B hB hne => h.apart C hC B hB hne) (fun C hC => disk_open hC)
    fun C hC => by obtain ⟨-, -, -, f, hf, -⟩ := hC; exact hf.1.1.1.2.1.2.nonempty

/-- The properties at a field of the fibre. -/
structure Fbr (K : ℝ) (s : Side) (v : ℂ) (z : BankPair) (X1 : HField → Curve) (N : ℕ → HField → Measure HField) (g : HField) : Prop where
  pth : Pth K s v g
  eq : geometricBanks K (s.rootWord K) v g = z
  ver : ∀ n, ∀ᵐ g' ∂N n g, fullLift K (s.rootWord K) v g' = X1 g'
  law : ∀ n, g ∈ Sn K s v n → AEMeasurable (gN K s v n) (N n g) ∧
    (∃ d', coverGraphs K .bare (ul s n) (Zb K s n (gN K s v n g)) d' ((N n g).map (gN K s v n))) ∧
    ∀ᵐ g' ∂N n g, Pth K s v g' ∧ g' ∈ Sn K s v n ∧ Fp K s v n g' = Fp K s v n g ∧ Zb K s n (gN K s v n g') = Zb K s n (gN K s v n g)

variable {X1 : HField → Curve} {N : ℕ → HField → Measure HField} {g : HField}

/-- Finitely many disks have good cells for all large indices. -/
theorem Fbr.cells (hK : narrow K) (hv : v ∈ H) (h : Fbr K s v z X1 N g) (A : Finset z.disks) : ∀ᶠ n in atTop, ∃ e : Chamber → RoundCell,
    (∀ C ∈ A, (e C.1).coverValid K (s.rootWord K) v z C.1 ∧ ((e C.1).projected v).genuine v = ∅ ∧
      Gd K (N n g) (e C.1) v C.1 (fullLift K (s.rootWord K) v)) ∧ iIndepFun (fun C : A => (e C.1.1).coverField K v) (N n g) := by
  have h1 := late_ev h.pth (A.image Subtype.val) (fun C hC => by
    obtain ⟨D, -, rfl⟩ := Finset.mem_image.1 hC; rw [h.eq]; exact D.2)
  filter_upwards [h1] with n hn
  obtain ⟨t, κ, κ', c, hc⟩ := hn
  obtain ⟨l1, ⟨d', l2⟩, l3⟩ := h.law n c.mem
  obtain ⟨e, e1, e2⟩ := fib_cells hK hv h.pth c l1 l2 l3
  rw [h.eq] at e1
  have hm : ∀ C ∈ A, C.1 ∈ Ld K s v n g t κ' := fun C hC => hc _ (Finset.mem_image_of_mem _ hC)
  refine ⟨e, fun C hC => e1 _ (hm C hC), ?_⟩
  let q : A → Ld K s v n g t κ' := fun C => ⟨C.1.1, hm C.1 C.2⟩
  have hq : Function.Injective q := fun C D e => Subtype.ext (Subtype.ext (congrArg (fun x : Ld K s v n g t κ' => x.1) e))
  exact e2.precomp hq

/-- **The cells of the banks on a fibre.** -/
theorem limit (hK : narrow K) (hv : v ∈ H) {μ : Measure HField} [IsProbabilityMeasure μ] (hNp : ∀ n g, IsProbabilityMeasure (N n g))
    (hNm : ∀ n A, MeasurableSet A → Measurable fun g => N n g A) (hav : ∀ n A, MeasurableSet A → ∫⁻ g, N n g A ∂μ = μ A) (hX1 : Measurable X1)
    (hF : ∀ᵐ g ∂μ, Fbr K s v z X1 N g) (hX : ∀ᵐ g ∂μ, fullLift K (s.rootWord K) v g = X1 g) : ∃ d, coverGraphs K (s.rootWord K) v z d μ := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨g₀, h₀⟩ := hF.exists
  have hw := h₀.pth.fine.whole'
  have hA := h₀.pth.gen
  have hz := h₀.pth.isb
  have hocc := h₀.pth.occ
  rw [h₀.eq] at hz hocc
  have hP := pre_of_ordered hz.ord
  have hct := disks_count hP
  have harc : ∀ s, Arc0 (z s) := arc_of hz (lift_end hA hw) (lift_ok hw hA v h₀.pth.fine.start).1.2.1
  -- one choice of the cells
  have hch : ∀ C ∈ z.disks, ∃ d : RoundCell, d.coverValid K (s.rootWord K) v z C ∧ (d.projected v).genuine v = ∅ := fun C hC => by
    obtain ⟨n, e, he, -⟩ := (h₀.cells hK hv {⟨C, hC⟩}).exists
    exact ⟨e C, (he ⟨C, hC⟩ (Finset.mem_singleton_self _)).1, (he ⟨C, hC⟩ (Finset.mem_singleton_self _)).2.1⟩
  have hne : Nonempty RoundCell := by
    obtain ⟨n, e, -⟩ := (h₀.cells hK hv ∅).exists
    exact ⟨e ⟨∅, pole, pole⟩⟩
  choose! d hd using hch
  have hcf : ∀ C ∈ z.disks, ContinuousOn (d C).f (closure half) := fun C hC => (hd C hC).1.1.1.1.1.2
  have hm : ∀ C ∈ z.disks, Measurable ((d C).coverField K v) := fun C hC =>
    meas_cov hv (hd C hC).1 (hz.disk C hC) (hocc.2.2.1.mono (subset_biUnion_of_mem (u := fun C : Chamber => C.U) hC))
  have hE : ∀ C ∈ z.disks, MeasurableSet {g | C.piece (X1 g) = mapOn ((d C).f ∘ exchange) (closure half) (Gc K ((d C).coverField K v g))} :=
    fun C hC => meas_chd (hm C hC) (hcf C hC) hX1
  -- the cells for the laws `N n g`
  have key : ∀ᵐ g ∂μ, ∀ A : Finset z.disks, ∀ᶠ n in atTop, (∀ C ∈ A, (∀ B, MeasurableSet B → N n g ((d C.1).coverField K v ⁻¹' B) = Jc K B) ∧
      N n g {g | C.1.piece (X1 g) = mapOn ((d C.1).f ∘ exchange) (closure half) (Gc K ((d C.1).coverField K v g))}ᶜ = 0) ∧
        iIndepFun (fun C : A => (d C.1.1).coverField K v) (N n g) := by
    filter_upwards [hF] with g hg A
    filter_upwards [hg.cells hK hv A] with n hn
    obtain ⟨e, h1, h2⟩ := hn
    have hu : ∀ C ∈ A, EqOn (e C.1).f (d C.1).f (closure half) ∧ (e C.1).coverField K v = (d C.1).coverField K v := fun C hC => by
      obtain ⟨u1, u2⟩ := cell_uniq (h1 C hC).1 (hd C.1 C.2).1 (hz.disk C.1 C.2) harc C.2
      exact ⟨u1, funext u2⟩
    refine ⟨fun C hC => ?_, ?_⟩
    · obtain ⟨u1, u2⟩ := hu C hC
      obtain ⟨l1, l2⟩ := (h1 C hC).2.2
      rw [u2] at l1 l2
      refine ⟨fun B hB => by rw [← l1.2, Measure.map_apply (hm C.1 C.2) hB], ?_⟩
      have h3 := Gc_half hK
      rw [← l1.2] at h3
      refine ae_iff.1 ?_
      filter_upwards [l2, hg.ver n, ae_of_ae_map l1.1 h3] with g' b1 b2 b3
      rw [← b2, b1, mapOn_eq b3]
      refine N60_4Fin.map_congr fun x hx => ?_
      exact u1 (N17_2Raw.mapsTo_exchange (b3 hx))
    · have : (fun C : A => (e C.1.1).coverField K v) = fun C : A => (d C.1.1).coverField K v := funext fun C => (hu C.1 C.2).2
      rw [← this]; exact h2
  -- the law of one field
  have hlaw : ∀ C : z.disks, ∀ B, MeasurableSet B → μ ((d C.1).coverField K v ⁻¹' B) = Jc K B := fun C B hB =>
    lim_const hNp (fun n => hNm n _ (hm C.1 C.2 hB)) (fun n => hav n _ (hm C.1 C.2 hB))
      (key.mono fun g hg => (hg {C}).mono fun n hn => (hn.1 C (Finset.mem_singleton_self C)).1 B hB)
  have hchd : ∀ C : z.disks, μ {g | C.1.piece (X1 g) = mapOn ((d C.1).f ∘ exchange) (closure half) (Gc K ((d C.1).coverField K v g))}ᶜ = 0 := fun C =>
    lim_const hNp (fun n => hNm n _ (hE C.1 C.2).compl) (fun n => hav n _ (hE C.1 C.2).compl)
      (key.mono fun g hg => (hg {C}).mono fun n hn => (hn.1 C (Finset.mem_singleton_self C)).2)
  have hGd : ∀ C ∈ z.disks, Gd K μ (d C) v C (fullLift K (s.rootWord K) v) := fun C hC => by
    have h1 : HasLawOn μ ((d C).coverField K v) (Jc K) := ⟨(hm C hC).aemeasurable, by
      ext B hB; rw [Measure.map_apply (hm C hC) hB]; exact hlaw ⟨C, hC⟩ B hB⟩
    refine ⟨h1, ?_⟩
    have h3 := Gc_half hK
    rw [← h1.2] at h3
    filter_upwards [ae_iff.2 (hchd ⟨C, hC⟩), hX, ae_of_ae_map h1.1 h3] with g b1 b2 b3
    rw [b2, b1, mapOn_eq b3]
  -- the independence
  have hind : iIndepFun (fun C : z.disks => (d C.1).coverField K v) μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro A sets hs
    have hms : MeasurableSet (⋂ C ∈ A, (d C.1).coverField K v ⁻¹' sets C) := A.measurableSet_biInter fun C hC => hm C.1 C.2 (hs C hC)
    refine lim_const hNp (fun n => hNm n _ hms) (fun n => hav n _ hms) (key.mono fun g hg => (hg A).mono fun n hn => ?_)
    have h1 := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hn.2) Finset.univ (sets := fun C : A => sets C.1) fun C _ => hs C.1 C.2
    have e1 : (⋂ C ∈ (Finset.univ : Finset A), (d C.1.1).coverField K v ⁻¹' sets C.1) = ⋂ C ∈ A, (d C.1).coverField K v ⁻¹' sets C := by
      ext g'; simp
    rw [e1] at h1
    rw [h1, Finset.univ_eq_attach, Finset.prod_attach A (fun C => N n g ((d C.1).coverField K v ⁻¹' sets C))]
    exact Finset.prod_congr rfl fun C hC => by rw [(hn.1 C hC).1 _ (hs C hC), hlaw C _ (hs C hC)]
  exact ⟨d, graphs_of hK hct (fun C hC => ⟨(hd C hC).1, (hd C hC).2, hGd C hC⟩) hind⟩

end IGBlueprint.Lib.N57_2Fin
