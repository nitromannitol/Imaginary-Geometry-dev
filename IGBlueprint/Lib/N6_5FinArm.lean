import IGBlueprint.Lib.N6_5FinPar

/-!
# Node 6.5: the path of one disk changed after a visit, and kept off the far shore

* `arm_move`: for almost every path `ζ` of the disk `i` that visits the closed set `K` there is a
  path off a given null set with the same part up to that visit, and off the closed boundary set
  `S` afterwards;
* `arm_off`: with positive probability the path of a disk with both ends off `S` misses `S`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N15_4Fin

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

variable {σ : Side} {c : Curve} {k b : ℝ} {w : Word}

theorem flow_ordinary (hk : flowing k) : ordinary k := ⟨hk.1, hk.2.le⟩

theorem shore_half {σ : Side} : Disjoint (shore σ) half := by
  rw [disjoint_left]
  intro z hz hh
  obtain ⟨u, hu, rfl⟩ := hh
  rcases shore_cases hz with h | ⟨x, -, h⟩
  · exact OnePoint.coe_ne_infty _ h
  · have e : u = (x : ℂ) := OnePoint.coe_injective h
    have hu' : 0 < u.im := hu
    rw [e, Complex.ofReal_im] at hu'
    exact lt_irrefl _ hu'

/-- **A path of a disk changed after its visit of `K`.** -/
theorem arm_move (hk : flowing k) (hw : w.legal) (hb : -2 < b) (i : Disks σ c)
    {K : Set Sph} (hK : IsClosed K) (hKh : K ⊆ half) {S : Set Sph} (hS : IsClosed S)
    (hSh : Disjoint S half) (hl : c.run (representative i).last ∉ S) {N : Set Curve}
    (hN : armLaw k w b i N = 0) :
    ∀ᵐ ζ ∂armLaw k w b i, ζ.firstTime K < 1 →
      ∃ ζ', ζ' ∉ N ∧ Off K S ζ' ∧ ζ'.through K = ζ.through K := by
  have ho := flow_ordinary hk
  obtain ⟨hvl, -⟩ := armWord_spec hw hb i
  set v := armWord w b i
  set p := representative i with hpdef
  obtain ⟨hp, hs, -⟩ := rep_info i
  have hf := chart_cont hp
  have hi := chart_inj hp
  have hfh : MapsTo p.chart half half := chart_half hp
  have hct := left_contacts hp hs
  have h0 : p.chart (pt 0) ∉ K := by
    rw [chart_zero hp]
    exact fun h => disjoint_left.1 shore_half hct.1.2 (hKh h)
  have h1 : p.chart pole ∉ K := by
    rw [chart_pole hp]
    exact fun h => disjoint_left.1 shore_half hct.2.2 (hKh h)
  have hpS : p.chart pole ∉ S := by rwa [chart_pole hp]
  have hKS : Disjoint (pull p.chart K) (realPt '' reals p.chart S) := by
    rw [disjoint_left]
    rintro _ hz ⟨x, hx, rfl⟩
    exact disjoint_left.1 hSh hx (hKh hz.2)
  have hm := ae_chart ho.1 hp hvl.1
  have hN' : chordal k v {z | z.map p.chart ∈ N} = 0 := Measure.preimage_null_of_map_null hm hN
  have hgood := legal_good ho hvl
  have hN2 : chordal k v ({z | z.map p.chart ∈ N} ∪ {z | ¬Good z}) = 0 :=
    measure_union_null hN' hgood
  have hmove := chord_move hk hvl (isClosed_pull hf hK) (fun h => h0 h.2) (fun h => h1 h.2)
    (compact_reals hf hS hpS) hKS hN2
  have : IsProbabilityMeasure (chordal k v) := StageLaw.isProbabilityMeasure_chordal ho.1 hvl.1
  have hpre := N23_1Fin.ae_exists_preimage (P := chordal k v) hm (hgood.and hmove)
  have hSoff : MapsTo p.chart half Sᶜ := fun z hz h => disjoint_left.1 hSh h (hfh hz)
  filter_upwards [hpre] with ζ hζ hhit
  obtain ⟨z, ⟨hz, hzm⟩, rfl⟩ := hζ
  -- the chord visits the pulled set
  have hzhit : z ∈ (setStop (pull p.chart K)).hits := by
    have hx := first_spec hK hhit
    have hx' : (z.map p.chart).run ((z.map p.chart).firstTime K) ∈ (z.map p.chart).trace :=
      mem_trace_of (ft_mem K _)
    rw [N19_2.trace_map_eq hz.2.2.2 hf] at hx'
    obtain ⟨_, ⟨t, ht, rfl⟩, he⟩ := hx'
    refine ⟨⟨t, ht⟩, ?_⟩
    rw [← N1_2.run_eq_rep]
    exact ⟨hz.2.2.2 (mem_trace_of ht), by show p.chart (z.run t) ∈ K; rw [he]; exact hx⟩
  obtain ⟨z', hoff, hz'N, hthr⟩ := hzm hzhit
  have hz' : Good z' := by
    by_contra hn
    exact hz'N (Or.inr hn)
  have hzlt : z.firstTime (pull p.chart K) < 1 :=
    firstTime_lt (isClosed_pull hf hK) (by rw [show z.finish = pole from hz.2.2.1]; exact fun h => h1 h.2)
      hzhit
  refine ⟨z'.map p.chart, fun h => hz'N (Or.inl h), ?_,
    map_through hz' hz hf hi hK h0 hoff.1 hzlt hthr⟩
  obtain ⟨φ, hφ⟩ := par_map hz'.1 hz'.2.2.2 hf hi
  have hfirst := map_first hz'.2.2.2 hf hφ hK hoff.1
  have hI := ft_mem (pull p.chart K) z'
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  refine ⟨?_, ?_⟩
  · rw [hfirst, ← hφ.one]
    exact hφ.mono hI h1I hoff.1
  · have him := hφ.image hI h1I
    rw [hφ.one] at him
    have hφI := hφ.mem _ hI
    rw [hfirst, N15_1.trace_part _ hφI.1 hφI.2 le_rfl, him,
      show (fun t => p.chart (z'.run t)) '' Icc (z'.firstTime (pull p.chart K)) 1 =
        p.chart '' (z'.run '' Icc (z'.firstTime (pull p.chart K)) 1) from
        (image_image _ _ _).symm]
    have hoff2 := hoff.2
    rw [N15_1.trace_part _ hI.1 hI.2 le_rfl] at hoff2
    exact image_off hSoff hpS
      ((image_mono (Icc_subset_Icc hI.1 le_rfl)).trans hz'.2.2.2) hoff2

/-- **A path of a disk with both ends off `S` misses `S` with positive probability.** -/
theorem arm_off (hk : flowing k) (hw : w.legal) (hb : -2 < b) (i : Disks σ c) {S : Set Sph}
    (hS : IsClosed S) (hSh : Disjoint S half) (hf0 : c.run (representative i).first ∉ S)
    (hl : c.run (representative i).last ∉ S) :
    0 < armLaw k w b i {ζ | Disjoint ζ.trace S} := by
  have ho := flow_ordinary hk
  obtain ⟨hvl, -⟩ := armWord_spec hw hb i
  set v := armWord w b i
  set p := representative i with hpdef
  obtain ⟨hp, hs, -⟩ := rep_info i
  have hf := chart_cont hp
  have hfh : MapsTo p.chart half half := chart_half hp
  have hpS : p.chart pole ∉ S := by rwa [chart_pole hp]
  have h0S : p.chart (pt 0) ∉ S := by rwa [chart_zero hp]
  have hSoff : MapsTo p.chart half Sᶜ := fun z hz h => disjoint_left.1 hSh h (hfh hz)
  have hcomp := compact_reals hf hS hpS
  -- the real points read in `S` lie in a band
  obtain ⟨β₁, β₂, hβ, hββ, hband⟩ : ∃ β₁ β₂, 0 < β₁ ∧ β₁ ≤ β₂ ∧ reals p.chart S ⊆ N15_4Fin.band β₁ β₂ := by
    have h0 : (0 : ℝ) ∉ reals p.chart S := by
      show p.chart (realPt 0) ∉ S
      rwa [show realPt 0 = pt 0 by simp [realPt]]
    obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 hcomp.isClosed.isOpen_compl 0 h0
    obtain ⟨M, hM⟩ := hcomp.isBounded.exists_norm_le
    refine ⟨ε, max ε M, hε, le_max_left _ _, fun x hx => ⟨?_, (hM x hx).trans (le_max_right _ _)⟩⟩
    by_contra hn
    exact hεs (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact not_le.1 hn) hx
  have hm := ae_chart ho.1 hp hvl.1
  refine (avoid_pos hk hvl hβ hββ).trans_le ?_
  refine (measure_mono ?_).trans (Measure.le_map_apply hm _)
  rintro z ⟨hz, hd⟩
  show Disjoint (z.map p.chart).trace S
  rw [N19_2.trace_map_eq hz.2.2.2.1 hf]
  exact image_off hSoff hpS hz.2.2.2.1 (hd.mono_right (image_mono hband))

end IGBlueprint.Lib.N6_5Fin
