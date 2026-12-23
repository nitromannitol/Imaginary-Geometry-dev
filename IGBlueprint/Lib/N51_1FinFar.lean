import IGBlueprint.Lib.N51_1FinFrB
import IGBlueprint.Lib.N49_2FinMkrMov

/-!
# Node 51.1: `FarStep`

`farStep`: if the cut to `u` separates `v`, then the cut to `u` and the field off the cell of `u` determine the cut to `v` and the unsigned
field there. Up to the first time `S` at which `u` is lost, the path to `v` is read from the cut to `u`. After `S` it is a function of the
word at `S` and of the field in the domain at `S`, which does not meet the cell of `u`. `SameStep` gives that `u` is lost before the fusion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_1Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (Run toH toD toD_toH)
open IGBlueprint.Lib.N49_1Fin (Ur)
open IGBlueprint.Lib.N49_2Fin (Oth oth_of_split branch_mkr)
open IGBlueprint.Lib.N33_1Fin (hd dh)
open IGBlueprint.Lib.N35_2Fin (Good ae_good)


variable {K : ℝ} {w : Word} {u v : ℂ}

theorem mem_ur_iff (hv : v ∈ H) (hu : u ∈ H) {b : Radial} (tb : Tame b) (t : ℝ≥0) : pt u ∈ Ur v b t ↔ hd v u ∈ b.dom t := by
  rw [← ur_eq]
  constructor
  · rintro ⟨z, hz, he⟩
    have h1 : z = toD v (pt u) := by rw [← he, toD_toH hv (le_of_lt (N33_1Fin.mem_D.1 (dom_sub tb t hz)))]
    have h2 : hd v u = toD v (pt u) := by rw [← toH_hd hv hu, toD_toH hv (le_of_lt (hd_lt hv hu))]
    rw [h2, ← h1]; exact hz
  · exact fun h => ⟨_, h, toH_hd hv hu⟩

/-- The time at which `u` is lost. -/
theorem lost {b : Radial} (tb : Tame b) (T : Radial → ℝ≥0) {x : ℂ} (h : x ∉ b.dom (T b)) :
    sur {x} T b ≤ T b ∧ x ∉ b.dom (sur {x} T b) ∧ ∀ t < sur {x} T b, x ∈ b.dom t := by
  have h1 := sur_least isCompact_singleton T tb (B := {x})
  refine ⟨h1.2 (Or.inr le_rfl), ?_, fun t ht => ?_⟩
  · rcases h1.1 with h2 | h2
    · exact fun h3 => h2 (singleton_subset_iff.2 h3)
    · exact fun h3 => h (N21_3.radialDomain_anti h2 h3)
  · by_contra h2
    exact absurd (h1.2 (Or.inl fun h3 => h2 (singleton_subset_iff.1 h3))) (not_le.2 ht)

/-- What is used of one field. -/
structure FarG (K : ℝ) (w : Word) (u v : ℂ) (ε : ℝ) (g : HField) : Prop where
  ta : Tame (radialTarget K w u g)
  ra : Run (w.circular K u) (radialTarget K w u g)
  tb : Tame (radialTarget K w v g)
  rb : Run (w.circular K v) (radialTarget K w v g)
  good : Good (w.circular K v) ε K (0 / Real.sqrt K) (radialTarget K w v g)
  start : (radialTarget K w v g).atCut (w.circular K v) 0 = w.circular K v
  o1 : Oth v u (radialTarget K w v g) (radialTarget K w u g)
  o2 : Oth u v (radialTarget K w u g) (radialTarget K w v g)
  same : pt u ∈ Fusion.cell (fusedAt K w g v) → Fusion.cell (fusedAt K w g v) = Fusion.cell (fusedAt K w g u)
  re : ∀ s : ℚ≥0, let b := radialTarget K w v g
    let S := sur {hd v u} (fun r => r.firstFull (w.circular K v)) b
    let R := jointDisk K 0 ((w.diskConstant K v, b.atCut (w.circular K v) S), b.rechart 0 (chi K) 0 S (diskTargetField K v g))
    (b.rest S).W s = R.W s ∧ ∀ i, (b.rest S).V i s = R.V i s

theorem split_word (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hv : v ∈ H) (hne : u ≠ v) : ∀ᵐ g ∂w.field K,
    agreeToSplit half (pt u) (pt v) ((radialTarget K w u g).path.map (diskToHalf u)) ((radialTarget K w v g).path.map (diskToHalf v)) := by
  have h := (h35 K w hK.1 hw half (pt 0) pole id N17_2Close.stripChart_id).2.2.2 (pt u) (N49_1Fin.mem_chalf hu) (pt v)
    (N49_1Fin.mem_chalf hv) fun e => hne (OnePoint.coe_injective e).symm
  filter_upwards [h] with g hg
  rw [N1_1.map_id, N1_1.map_id, branch_mkr hu, branch_mkr hv] at hg
  exact hg

theorem farG_ae (h35 : Open35_3) (sS : SameStep) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hv : v ∈ H) (hne : u ≠ v) :
    ∃ ε, ∀ᵐ g ∂w.field K, FarG K w u v ε g := by
  obtain ⟨ε₀, M₀, hC₀⟩ := ctx hK hw hu
  obtain ⟨ε, M, hC⟩ := ctx hK hw hv
  obtain ⟨m₀, L₀⟩ := pr_law h35 hK hw hu
  obtain ⟨m, L⟩ := pr_law h35 hK hw hv
  have p₀ := hC₀.pair
  have p := hC.pair
  have q := N24_2Fin.ae_pair hC.data.fst (ae_good (μ := 0 / Real.sqrt K) hC.pos hC.eps hC.cls)
  have s := restart hC (stop_sur (B := {hd v u}) isCompact_singleton hC.stop (hC.good.mono fun _ h => h.1))
  rw [← L₀] at p₀
  rw [← L] at p q s
  refine ⟨ε, ?_⟩
  filter_upwards [ae_of_ae_map m₀ p₀, ae_of_ae_map m p, ae_of_ae_map m q, ae_of_ae_map m s, split_word h35 hK hw hu hv hne,
    split_word h35 hK hw hv hu (Ne.symm hne), sS h35 K w hK hw v hv u hu] with g a1 a2 a3 a4 a5 a6 a7
  exact ⟨a1.1, a1.2.1, a2.1, a2.2.1, a3.1, a3.2, oth_of_split a2.2.1.whole hv a1.2.1.whole hu a6,
    oth_of_split a1.2.1.whole hu a2.2.1.whole hv a5, fun h => (a7 h).1, a4⟩

/-- **The path to `v` is determined.** -/
theorem far_path (hu : u ∈ H) (hv : v ∈ H) {ε : ℝ} {g g' : HField} (h : FarG K w u v ε g) (h' : FarG K w u v ε g')
    (hp : Fusion.past (fusedAt K w g u) = Fusion.past (fusedAt K w g' u)) (ho : OffEq (Fusion.cell (fusedAt K w g u)) g g')
    (hn : pt v ∉ Fusion.cell (fusedAt K w g u)) : radialTarget K w v g = radialTarget K w v g' ∧
      ∀ ψ : DiskTest, tsupport (ψ : ℂ → ℝ) ⊆ (radialTarget K w v g).dom ((radialTarget K w v g).firstFull (w.circular K v)) →
        diskTargetField K v g ψ = diskTargetField K v g' ψ := by
  have hcu : ∀ {g : HField}, FarG K w u v ε g → Fusion.cell (fusedAt K w g u) =
      Ur u (radialTarget K w u g) ((radialTarget K w u g).firstFull (w.circular K u)) := fun h =>
    (cell_eq h.ta h.ra.gen h.ra.whole hu _).trans (ur_eq u _ _)
  have hcv : ∀ {g : HField}, FarG K w u v ε g → Fusion.cell (fusedAt K w g v) =
      Ur v (radialTarget K w v g) ((radialTarget K w v g).firstFull (w.circular K v)) := fun h =>
    (cell_eq h.tb h.rb.gen h.rb.whole hv _).trans (ur_eq v _ _)
  have hc : Fusion.cell (fusedAt K w g' u) = Fusion.cell (fusedAt K w g u) := by
    show (Fusion.past (fusedAt K w g' u)).atPoint u = (Fusion.past (fusedAt K w g u)).atPoint u
    rw [hp]
  have hlost : ∀ {g : HField}, FarG K w u v ε g → pt v ∉ Fusion.cell (fusedAt K w g u) →
      hd v u ∉ (radialTarget K w v g).dom ((radialTarget K w v g).firstFull (w.circular K v)) := fun h hn h1 => by
    have h2 := (mem_ur_iff hv hu h.tb _).2 h1
    rw [← hcv h] at h2
    refine hn ?_
    rw [← h.same h2, hcv h]
    exact mem_ur v h.tb _
  obtain ⟨l1, l2, l3⟩ := lost h.tb (fun r => r.firstFull (w.circular K v)) (hlost h hn)
  obtain ⟨-, l2', l3'⟩ := lost h'.tb (fun r => r.firstFull (w.circular K v)) (hlost h' (hc ▸ hn))
  have re := h.re
  have re' := h'.re
  have good := h.good
  have good' := h'.good
  have st : (radialTarget K w v g).atCut (w.circular K v) 0 = (radialTarget K w v g').atCut (w.circular K v) 0 := h.start.trans h'.start.symm
  have far : ∀ t, hd v u ∈ (radialTarget K w v g).dom t → (radialTarget K w v g).dom t = (radialTarget K w v g').dom t := fun t ht =>
    dom_far hu hv h.ra.whole h'.ra.whole h.ra.gen h'.ra.gen h.ta h'.ta h.tb h'.tb h.o1 h'.o2 hp (hcu h ▸ hn) ((mem_ur_iff hv hu h.tb t).2 ht)
  have far' : ∀ t, hd v u ∈ (radialTarget K w v g').dom t → (radialTarget K w v g').dom t = (radialTarget K w v g).dom t := fun t ht =>
    dom_far hu hv h'.ra.whole h.ra.whole h'.ra.gen h.ra.gen h'.ta h.ta h'.tb h.tb h'.o1 h.o2 hp.symm (hcu h' ▸ hc ▸ hn)
      ((mem_ur_iff hv hu h'.tb t).2 ht)
  have off := cell_off hu hv h.rb.gen h.ta h.tb h.o1 (T := (radialTarget K w u g).firstFull (w.circular K u)) (hcu h ▸ hn)
    (fun hx => l2 ((mem_ur_iff hv hu h.tb _).1 hx)) fun t ht => (mem_ur_iff hv hu h.tb t).2 (l3 t ht)
  rw [← hcu h] at off
  simp only at re re'
  set b := radialTarget K w v g
  set b' := radialTarget K w v g'
  set a := w.circular K v
  set S := sur {hd v u} (fun r => r.firstFull a) b with hS
  have eS : sur {hd v u} (fun r => r.firstFull a) b' = S := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
    · exact l2 (by have := l3' S hlt; rwa [far' S this] at this)
    · exact l2' (by have := l3 _ hlt; rwa [far _ this] at this)
  rw [eS] at re'
  have hpath := fun t (ht : t ≤ S) => path_eq good good' st (S := S) (fun t ht => far t (l3 t ht)) ht
  have hinv : b.inv S = b'.inv S := N23_1.radialInv_eq_of_prefix fun t ht => (hpath t ht).1
  have hf : ∀ ψ : DiskTest, tsupport (ψ : ℂ → ℝ) ⊆ b.dom S → diskTargetField K v g ψ = diskTargetField K v g' ψ := fun ψ hψ => by
    rw [read_disk K hv, read_disk K hv, ho _ ?_]
    refine (supp_ht hv ψ).trans ?_
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨N33_1Fin.dh_mem hv (in_D ψ hz), fun h1 => ?_⟩
    have h2 : toH v z = pt (dh v z) := N33_1Fin.diskToHalf_pt fun h => N33_1Fin.one_sub_ne (in_D ψ hz) (by rw [h, sub_self])
    have h3 : pt (dh v z) ∈ Ur v b S := by rw [← h2, ← ur_eq]; exact mem_image_of_mem _ (hψ hz)
    exact Set.disjoint_left.1 off h3 h1
  have hre : b.rechart 0 (chi K) 0 S (diskTargetField K v g) = b'.rechart 0 (chi K) 0 S (diskTargetField K v g') :=
    rechart_read h.tb.cset hinv (chi K) hf
  have hcut : b.atCut a S = b'.atCut a S := by
    unfold Radial.atCut
    rw [(hpath S le_rfl).1]
    simp only [(hpath S le_rfl).2]
  rw [hre, hcut] at re
  have hdense : Dense (range fun s : ℚ≥0 => (s : ℝ≥0)) := dense_of_exists_between fun x y hxy => by
    obtain ⟨s, h0, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn x y).1 hxy
    let s' : ℚ≥0 := ⟨s, h0⟩
    have e : (s' : ℝ≥0) = Real.toNNReal s := by
      apply NNReal.coe_injective
      rw [Real.coe_toNNReal _ (Rat.cast_nonneg.2 h0)]
      have h3 : ((s' : ℚ≥0) : ℚ) = s := rfl
      rw [← h3]
      push_cast
      rfl
    exact ⟨Real.toNNReal s, ⟨s', e⟩, h1, h2⟩
  have cs : Continuous fun s : ℝ≥0 => S + s := continuous_const.add continuous_id
  have hW : ∀ t, b.W t = b'.W t := fun t => by
    rcases le_total t S with h1 | h1
    · exact (hpath t h1).1
    · have := Continuous.ext_on hdense (good.contW.comp cs) (good'.contW.comp cs) (by
        rintro _ ⟨s, rfl⟩; exact (re s).1.trans (re' s).1.symm)
      have h2 := congrFun this (t - S)
      simp only [Function.comp, add_tsub_cancel_of_le h1] at h2
      exact h2
  have hV : ∀ i t, b.V i t = b'.V i t := fun i t => by
    rcases le_total t S with h1 | h1
    · exact (hpath t h1).2 i
    · have := Continuous.ext_on hdense ((good.contV i).comp cs) ((good'.contV i).comp cs) (by
        rintro _ ⟨s, rfl⟩; exact ((re s).2 i).trans ((re' s).2 i).symm)
      have h2 := congrFun this (t - S)
      simp only [Function.comp, add_tsub_cancel_of_le h1] at h2
      exact h2
  refine ⟨?_, fun ψ hψ => hf ψ (hψ.trans (N21_3.radialDomain_anti l1))⟩
  have e1 : b = ⟨b.W, b.V, b.life⟩ := rfl
  have e2 : b' = ⟨b'.W, b'.V, b'.life⟩ := rfl
  rw [e1, e2, funext hW, funext fun i => funext (hV i), good.life, good'.life]

/-- **`FarStep`** from `SameStep`. -/
theorem farStep (sS : SameStep) : FarStep := by
  intro h35 K w hK hw u hu v hv
  by_cases hne : u = v
  · subst hne
    obtain ⟨ε, M, hC⟩ := ctx hK hw hu
    obtain ⟨m, L⟩ := pr_law h35 hK hw hu
    have p := hC.pair
    rw [← L] at p
    refine ⟨_, ae_of_ae_map m p, fun g hg g' _ _ _ hn => absurd ?_ hn⟩
    have hc : Fusion.cell (fusedAt K w g u) = _ := cell_eq hg.1 hg.2.1.gen hg.2.1.whole hu _
    rw [hc, ur_eq]
    exact mem_ur u hg.1 _
  · obtain ⟨ε, hae⟩ := farG_ae h35 sS hK hw hu hv hne
    refine ⟨_, hae, fun g h g' h' hp ho hn => ?_⟩
    obtain ⟨e, hf⟩ := far_path hu hv h h' hp ho hn
    refine ⟨?_, ?_⟩
    · show ((radialTarget K w v g).arc ((radialTarget K w v g).firstFull (w.circular K v))).map (diskToHalf v) =
        ((radialTarget K w v g').arc ((radialTarget K w v g').firstFull (w.circular K v))).map (diskToHalf v)
      rw [e]
    · show unsg K ((radialTarget K w v g).W ((radialTarget K w v g).firstFull (w.circular K v)))
          ((radialTarget K w v g).rechart 0 (chi K) 0 ((radialTarget K w v g).firstFull (w.circular K v)) (diskTargetField K v g)) =
        unsg K ((radialTarget K w v g').W ((radialTarget K w v g').firstFull (w.circular K v)))
          ((radialTarget K w v g').rechart 0 (chi K) 0 ((radialTarget K w v g').firstFull (w.circular K v)) (diskTargetField K v g'))
      rw [rechart_read h.tb.cset (r' := radialTarget K w v g') (by rw [e]) (chi K) hf, e]

end IGBlueprint.Lib.N51_1Fin
