import IGBlueprint.Lib.PrintedP4UMFRec
import IGBlueprint.Lib.PrintedP4UMFGlue
import IGBlueprint.Lib.PrintedP4OSLand
import IGBlueprint.Lib.P4R1DRay
import IGBlueprint.Lib.P4R1DKnown

/-!
# Whole interior lines for the mean off the traces

Two whole lines with the same record have the same passage and the same closed trace. A trace of an interior line,
stopped or whole, adds to the line only its start and possibly one real point, so that each of its points can be
joined to the real line inside the trace with one real point taken out, apart from countably many choices of
that point.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.P4R1D IGBlueprint.Lib.N28_2Fin
open IGBlueprint.PrintedIV.OneSidedLife (rpos life)

/-- Two whole lines with the same record have the same passage up to every time. -/
theorem umfWhole_agree {Ω Ω' : Type} {z : ℂ} {γ : Ω → Ray} {γ' : Ω' → Ray} {k θ : ℝ} {ω : Ω} {ω' : Ω'}
    (hf : Fine (around hWin z) (γ ω)) (hf' : Fine (around hWin z) (γ' ω'))
    (h : rayWhole z γ k θ ω = rayWhole z γ' k θ ω') (n : ℕ) :
    AgreeBefore (Passage.ray hWin z (γ ω) k θ) (Passage.ray hWin z (γ' ω') k θ) n := by
  refine agree_of_rayPast hf hf' (funext fun q => ?_)
  rw [rayPast_eq_rayWhole, rayPast_eq_rayWhole, h]

/-- Two whole lines with the same record have the same live times, positions and closed trace. -/
theorem umfWhole_trace {Ω Ω' : Type} {z : ℂ} {γ : Ω → Ray} {γ' : Ω' → Ray} {k θ : ℝ} {ω : Ω} {ω' : Ω'}
    (hf : Fine (around hWin z) (γ ω)) (hf' : Fine (around hWin z) (γ' ω'))
    (h : rayWhole z γ k θ ω = rayWhole z γ' k θ ω') :
    (Passage.ray hWin z (γ ω) k θ).I = (Passage.ray hWin z (γ' ω') k θ).I ∧
      EqOn (Passage.ray hWin z (γ ω) k θ).pos (Passage.ray hWin z (γ' ω') k θ).pos
        (Passage.ray hWin z (γ ω) k θ).I ∧
      rayAll z γ k θ ω = rayAll z γ' k θ ω' := by
  set A := Passage.ray hWin z (γ ω) k θ with hA
  set A' := Passage.ray hWin z (γ' ω') k θ with hA'
  have hag : ∀ n : ℕ, AgreeBefore A A' n := umfWhole_agree hf hf' h
  have hI : A.I = A'.I := by
    ext u
    obtain ⟨n, hn⟩ := exists_nat_gt u
    have h1 := Set.ext_iff.1 (hag n).live u
    simpa [hn] using h1
  have hpos : EqOn A.pos A'.pos A.I := by
    intro u hu
    obtain ⟨n, hn⟩ := exists_nat_gt u
    exact (hag n).pos ⟨hu, hn⟩
  refine ⟨hI, hpos, ?_⟩
  show closure (A.pos '' A.I) = closure (A'.pos '' A'.I)
  rw [← hI, image_congr hpos]

/-- The position of a fine ray is the position read on the ray's own clock. -/
theorem umfRay_pos {z : ℂ} {a : Ray} {k θ : ℝ} (hf : Fine (around hWin z) a) :
    EqOn (Passage.ray hWin z a k θ).pos (rpos a z) (life a z) := by
  intro t ht
  have h1 := hf.walks.exp_logPath ht (hf.ne_zero ht)
  have h2 : deck 0 (Ray.logPath (around hWin z) a t) = Ray.logPath (around hWin z) a t := by
    simp [deck]
  show Complex.exp (deck 0 (Ray.logPath (around hWin z) a t)) + z = _
  rw [h2, h1]
  rfl

/-- The closure of a stretch of a landing line adds only its start and its landing point. -/
theorem umfRay_closure {P : ℝ → ℂ} {I T : Set ℝ} {z : ℂ} (hI : IsOpen I) (hd : IsLowerSet I)
    (hP : ContinuousOn P I) (hb : ∀ s ∈ I, ‖P s - z‖ ≤ 4 * Real.exp s) (hT : IsClosed T)
    (hland : (∃ w : ℝ, Tendsto P (late I) (𝓝 (w : ℂ))) ∨ Tendsto P (late I) (Bornology.cobounded ℂ)) :
    closure (P '' (I ∩ T)) ⊆ P '' (I ∩ T) ∪ {z} ∪
      {v | v.im = 0 ∧ (late I).NeBot ∧ Tendsto P (late I) (𝓝 v)} := by
  intro v hv
  obtain ⟨x, hx, hxv⟩ := mem_closure_iff_seq_limit.1 hv
  choose u hu hux using hx
  set U : Ultrafilter ℕ := Ultrafilter.of atTop with hU
  have hUtop : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  set F : Ultrafilter ℝ := U.map u with hF
  have hPF : Tendsto P F (𝓝 v) := by
    show Tendsto (P ∘ u) U (𝓝 v)
    have e : P ∘ u = x := funext hux
    rw [e]
    exact hxv.mono_left hUtop
  have hIF : I ∈ F := show u ⁻¹' I ∈ U from univ_mem' fun n => (hu n).1
  have hTF : T ∈ F := show u ⁻¹' T ∈ U from univ_mem' fun n => (hu n).2
  have hlate : (∀ s ∈ I, Ioi s ∈ F) → v ∈ P '' (I ∩ T) ∪ {z} ∪
      {v | v.im = 0 ∧ (late I).NeBot ∧ Tendsto P (late I) (𝓝 v)} := by
    intro h
    have hle : (F : Filter ℝ) ≤ late I :=
      le_iInf₂ fun s hs => le_principal_iff.2 (inter_mem hIF (h s hs))
    have hne : (late I).NeBot := NeBot.mono F.neBot hle
    rcases hland with ⟨w, hw⟩ | hc
    · have e : v = (w : ℂ) := tendsto_nhds_unique hPF (hw.mono_left hle)
      refine Or.inr ⟨?_, hne, ?_⟩
      · rw [e, Complex.ofReal_im]
      · rw [e]; exact hw
    · refine absurd hPF ?_
      intro h1
      have h2 : Tendsto P F (Bornology.cobounded ℂ) := hc.mono_left hle
      have h3 : Disjoint (𝓝 v) (Bornology.cobounded ℂ) :=
        Metric.disjoint_nhds_cobounded v
      exact (F.neBot.map P).ne (disjoint_self.1 (h3.mono h1 h2))
  by_cases hbot : (F : Filter ℝ) ≤ atBot
  · refine Or.inl (Or.inr ?_)
    have h0 : Tendsto (fun s => 4 * Real.exp s) F (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.mono_left hbot).const_mul 4
      simpa using this
    have h1 : Tendsto (fun s => P s - z) F (𝓝 0) :=
      squeeze_zero_norm' (Filter.mem_of_superset hIF hb) h0
    have h2 : Tendsto P F (𝓝 z) := by simpa using h1.add_const z
    exact tendsto_nhds_unique hPF h2
  obtain ⟨m, hm⟩ : ∃ m : ℝ, Ioi m ∈ F := by
    by_contra h
    push Not at h
    refine hbot (atBot_basis.ge_iff.2 fun m _ => ?_)
    have := Ultrafilter.compl_mem_iff_notMem.2 (h m)
    rwa [compl_Ioi] at this
  by_cases htop : (F : Filter ℝ) ≤ atTop
  · exact hlate fun s _ => htop (Ioi_mem_atTop s)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, Iio M ∈ F := by
    by_contra h
    push Not at h
    refine htop (atTop_basis.ge_iff.2 fun M _ => ?_)
    have := Ultrafilter.compl_mem_iff_notMem.2 (h M)
    rwa [compl_Iio] at this
  have hIcc : Icc m M ∈ F :=
    mem_of_superset (inter_mem hm hM) fun s hs => ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  obtain ⟨c, -, hc⟩ := (isCompact_Icc (a := m) (b := M)).ultrafilter_le_nhds F
    (le_principal_iff.2 hIcc)
  have hcT : c ∈ T := hT.mem_of_tendsto (b := (F : Filter ℝ)) (f := id) hc hTF
  by_cases hcI : c ∈ I
  · have h1 : Tendsto P F (𝓝 (P c)) :=
      ((hP.continuousAt (hI.mem_nhds hcI)).tendsto).mono_left hc
    exact Or.inl (Or.inl ⟨c, ⟨hcI, hcT⟩, tendsto_nhds_unique h1 hPF⟩)
  refine hlate fun s hs => hc (Ioi_mem_nhds ?_)
  by_contra h
  exact hcI (hd (not_lt.1 h) hs)

/-- **The trace of an interior line, stopped or whole, is joined to the real line.** -/
theorem umfRay_joined {P : ℝ → ℂ} {I T : Set ℝ} {z : ℂ} (hI : IsOpen I) (hd : IsLowerSet I)
    (hP : ContinuousOn P I) (hb : ∀ s ∈ I, ‖P s - z‖ ≤ 4 * Real.exp s) (hz : 0 < z.im)
    (hT : IsClosed T) (hTl : IsLowerSet T) (hne : (I ∩ T).Nonempty)
    (hland : (∃ w : ℝ, Tendsto P (late I) (𝓝 (w : ℂ))) ∨ Tendsto P (late I) (Bornology.cobounded ℂ)) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ x0 ∉ E, (∃ y : ℝ, (y : ℂ) ∈ closure (P '' (I ∩ T))) →
      ∀ v ∈ closure (P '' (I ∩ T)), v ≠ (x0 : ℂ) →
        ∃ S ⊆ closure (P '' (I ∩ T)) \ {(x0 : ℂ)}, IsPreconnected S ∧ v ∈ S ∧ ∃ y : ℝ, (y : ℂ) ∈ S := by
  have hcl := umfRay_closure hI hd hP hb hT hland
  set L := {v : ℂ | v.im = 0 ∧ (late I).NeBot ∧ Tendsto P (late I) (𝓝 v)} with hL
  have hLs : L.Subsingleton := by
    rintro a ⟨-, hne', ha⟩ c ⟨-, -, hc⟩
    haveI := hne'
    exact tendsto_nhds_unique ha hc
  have hdiff : closure (P '' (I ∩ T)) \ (P '' (I ∩ T)) ⊆ {z} ∪ L := by
    rintro v ⟨hv, hvn⟩
    rcases hcl hv with (h | h) | h
    · exact absurd h hvn
    · exact Or.inl h
    · exact Or.inr h
  refine joined_of_path (S := closure (P '' (I ∩ T))) (P := P) (J := I ∩ T)
    ⟨fun a ha c hc u hu => ⟨hd hu.2 hc.1, hTl hu.2 hc.2⟩⟩ (hP.mono inter_subset_left)
    subset_closure Subset.rfl ((((countable_singleton z).union hLs.countable).mono hdiff)) ?_
  intro v hv hvim
  have hvz : v = z := by
    rcases hdiff hv with h | h
    · exact h
    · exact absurd h.1 hvim
  obtain ⟨c0, hc0⟩ := hne
  set c := min c0 (Real.log (z.im / 8)) with hc
  have hcJ : c ∈ I ∩ T := ⟨hd (min_le_left _ _) hc0.1, hTl (min_le_left _ _) hc0.2⟩
  have hsmall : ∀ t ≤ c, 4 * Real.exp t ≤ z.im / 2 := by
    intro t ht
    have h1 : Real.exp t ≤ z.im / 8 :=
      (Real.exp_le_exp.2 (ht.trans (min_le_right _ _))).trans_eq (Real.exp_log (by positivity))
    linarith
  refine ⟨c, hcJ, Or.inl ⟨?_, fun t ht h0 => ?_⟩⟩
  · rw [hvz]
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    set t := min c (Real.log (ε / 8)) with ht
    have htc : t ≤ c := min_le_left _ _
    have htJ : t ∈ I ∩ T := ⟨hd htc hcJ.1, hTl htc hcJ.2⟩
    refine ⟨P t, ⟨t, ⟨htJ, htc⟩, rfl⟩, ?_⟩
    have h1 : Real.exp t ≤ ε / 8 :=
      (Real.exp_le_exp.2 (min_le_right _ _)).trans_eq (Real.exp_log (by positivity))
    rw [dist_comm, dist_eq_norm]
    have h2 := hb t htJ.1
    linarith
  · have h1 := (hb t ht.1.1).trans (hsmall t ht.2)
    have h2 := Complex.abs_im_le_norm (P t - z)
    rw [Complex.sub_im, h0, zero_sub, abs_neg, abs_of_pos hz] at h2
    linarith

end IGBlueprint.PrintedIV
