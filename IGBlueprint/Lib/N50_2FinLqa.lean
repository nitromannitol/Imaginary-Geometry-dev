import IGBlueprint.Lib.N50_2FinLas
import IGBlueprint.Lib.N50_2FinLav
import IGBlueprint.Lib.N66_1FinAsm
import IGBlueprint.Lib.N47_2FinLawDis

/-!
# Node 50.2, `LawStep`: the assembly

`fib_law`: under the law given the record, the fields of the valid cells are independent and critical, and the pieces of the path are their chords.
`lawStep_of`: `LawStep` from `LaterStep`, `InnerStep`, `DetStep`, `KerStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N57_2Fin (Jc Gc Gc_half law_comp dil_graph crit_field meas_cov Gd graphs_of meas_chd)
open IGBlueprint.Lib.N27_5FinLR (mapOn mapOn_eq)
open InteractingSLE.Sec7.Lemma725RefFull (dilField measurable_dilField)

variable {d : Host} {F : SphereMap} {C : Chamber} {Z : BankPair} {T : Chamber} {e : Chamber → RoundCell}

theorem Smp.meas (S : Smp d F C Z) (hT : T ∈ Z.disks) {c : RoundCell} (hc : Val d Z T c) : Measurable (c.coverField d.K d.q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := S.band.bnd.shape
  exact meas_cov S.site.q_mem hc.1 (S.is.disk T hT) (h.mono (subset_biUnion_of_mem (u := fun C : Chamber => C.U) hT))

/-- **The cells under the law given the record.** -/
theorem fib_law (hD : DetStep) (hK : narrow d.K) (S : Smp d F C Z) (he : ∀ T ∈ Z.disks, Val d Z T (e T)) {D : PlaneField → Host}
    {ν : Measure PlaneField} [IsProbabilityMeasure ν] (hν : Fib d D ν) (hS : ∀ᵐ h ∂ν, ∃ F C Z, Smp (D h) F C Z) (hq : ∀ᵐ h ∂ν, (D h).q = d.q)
    (hG : AEMeasurable (fun h => (D h).g) ν) :
    coverFields d.K .bare d.q Z e (ν.map fun h => (D h).g) ∧
      ∀ T ∈ Z.disks, ∀ᵐ h ∂ν, T.piece (pth (D h)) = (Gc d.K ((e T).coverField d.K d.q (D h).g)).map ((e T).f ∘ exchange) := by
  have hx := fun T (hT : T ∈ Z.disks) => exists_src S hν.code hT
  have hne : Nonempty Src := ⟨.inl default⟩
  choose! x hx using hx
  have hc := fun T (hT : T ∈ Z.disks) => cell_det hD hK S hT (he T hT) (hx T hT)
  choose! a ha hc using hc
  -- the fields of the cells
  let A : Chamber → HField → HField := fun T => if h : 0 < a T then dilField (inv_pos.2 (inv_pos.2 h)) else id
  have hA : ∀ T (hT : T ∈ Z.disks), A T = dilField (inv_pos.2 (inv_pos.2 (ha T hT))) := fun T hT => dite_eq_left (ha T hT)
  have hAm : ∀ T, Measurable (A T) := fun T => by
    by_cases h : 0 < a T
    · rw [show A T = dilField (inv_pos.2 (inv_pos.2 h)) from dite_eq_left h]; exact measurable_dilField _
    · rw [show A T = id from dite_eq_right h]; exact measurable_id
  have good : ∀ᵐ h ∂ν, ∃ F' C', Smp (D h) F' C' Z ∧ Same d (D h) ∧ (D h).q = d.q ∧ ∀ T ∈ Z.disks, (x T).over (D h) F' T ∧ (x T).shp (D h) F' (e T).f (a T) ∧
      (e T).coverField d.K d.q (D h).g = A T ((x T).fld (D h)) := by
    filter_upwards [hS, hν.same, hq] with h ⟨F', C', Z', S'⟩ h2 h3
    have hZ : Z' = Z := by
      exact (hD d (D h) F F' C C' Z Z' hK S.clean S'.clean S.site S'.site S.res S'.res S.tame h2 S.fra S'.fra S.band S'.band).2.2
    subst hZ
    refine ⟨F', C', S', h2, h3, fun T hT => ?_⟩
    obtain ⟨-, b1, b2, b3⟩ := hc T hT (D h) F' C' Z' S' h2 h3
    exact ⟨b1, b2, by rw [hA T hT]; exact b3⟩
  have hm := fun T (hT : T ∈ Z.disks) => S.meas hT (he T hT)
  have hdil := fun T (hT : T ∈ Z.disks) => dil_graph hK (inv_pos.2 (inv_pos.2 (ha T hT)))
  have hl0 : ∀ T ∈ Z.disks, HasLawOn ν (fun h => (x T).fld (D h)) (Jc d.K) := fun T hT => hν.law _ (over_ok S hT (hx T hT))
  have hl1 : ∀ T ∈ Z.disks, HasLawOn ν (fun h => (e T).coverField d.K d.q (D h).g) (Jc d.K) := fun T hT => by
    refine law_comp (hl0 T hT) (hAm T) ?_ (good.mono fun h hh => ?_)
    · rw [hA T hT]; exact (hdil T hT).1.2
    · obtain ⟨F', C', -, -, -, b⟩ := hh; exact (b T hT).2.2
  refine ⟨⟨fun T hT => ⟨(he T hT).1, ?_⟩, ?_⟩, fun T hT => ?_⟩
  · rw [show (((e T).b.innerWord d.K).field d.K) = Jc d.K from (crit_field hK (he T hT).1.2.2.2.1 (he T hT).2).1]
    refine ⟨(hm T hT).aemeasurable, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable (hm T hT).aemeasurable hG]
    exact (hl1 T hT).2
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s B hB
    have h1 : iIndepFun (fun (T : s) h => (x T.1.1).fld (D h)) ν := hν.ind s (fun T => x T.1.1) (fun T => over_ok S T.1.2 (hx _ T.1.2)) fun T T' hne =>
      over_apart S T.1.2 T'.1.2 (fun e => hne (Subtype.ext (Subtype.ext e))) (hx _ T.1.2) (hx _ T'.1.2)
    have h2 : iIndepFun (fun (T : s) h => (e T.1.1).coverField d.K d.q (D h).g) ν := by
      refine (h1.comp (fun T : s => A T.1.1) fun T => hAm _).congr fun T => good.mono fun h hh => ?_
      obtain ⟨F', C', -, -, -, b⟩ := hh
      exact (b _ T.1.2).2.2.symm
    have h3 := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 h2) Finset.univ (sets := fun T : s => B T.1) fun T _ => hB T.1 T.2
    have hms : ∀ T ∈ s, MeasurableSet ((e T.1).coverField d.K d.q ⁻¹' B T) := fun T hT => hm T.1 T.2 (hB T hT)
    rw [Measure.map_apply_of_aemeasurable hG (s.measurableSet_biInter hms)]
    have e1 : (fun h => (D h).g) ⁻¹' (⋂ T ∈ s, (e T.1).coverField d.K d.q ⁻¹' B T) =
        ⋂ T ∈ (Finset.univ : Finset s), (fun h => (e T.1.1).coverField d.K d.q (D h).g) ⁻¹' B T.1 := by
      ext h; simp
    rw [e1, h3, Finset.univ_eq_attach, Finset.prod_attach s (fun T => ν ((fun h => (e T.1).coverField d.K d.q (D h).g) ⁻¹' B T))]
    exact Finset.prod_congr rfl fun T hT => by rw [Measure.map_apply_of_aemeasurable hG (hms T hT)]; rfl
  · have h1 := Gc_half hK
    have h2 := (hdil T hT).2
    rw [← (hl0 T hT).2] at h1 h2
    have h3 : ∀ᵐ h ∂ν, ∀ y, x T = .inr y → y.2.cham.piece ((closing (D h)).map exchange) =
        (Gc d.K (y.2.act d.K (ofl (D h)))).map (y.2.sp ∘ exchange) := by
      rcases hy : x T with l | y
      · exact ae_of_all _ fun h y hy' => by cases hy'
      · have h4 := hx T hT
        rw [hy] at h4
        filter_upwards [hν.drn y.1 y.2 h4.1] with h h5 y' hy'
        cases hy'; exact h5
    filter_upwards [good, ae_of_ae_map (hl0 T hT).1 h1, ae_of_ae_map (hl0 T hT).1 h2, h3] with h ⟨F', C', b1, b2, b3, b4⟩ b5 b6 b7
    obtain ⟨c1, c2, c3⟩ := b4 T hT
    have hv : Val (D h) Z T (e T) := by
      have := he T hT
      unfold Val at this ⊢
      rw [b2.K, b3]; exact this
    have key := chord_of b1 hT hv c1 (by rw [b2.K]; exact b5) (ha T hT) c2 (by
      rw [b2.K, b3, c3, hA T hT]; exact b6) (fun y hy => by rw [b2.K]; exact b7 y hy)
    rw [b2.K, b3] at key
    exact key

/-- The conditional law of the variable given an observation. -/
theorem given_mk {E Y : Type} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] [MeasurableSpace Y] {J : Measure E} [IsProbabilityMeasure J] {Z₀ : E → Y}
    (hZ : AEMeasurable Z₀ J) : Given J Z₀ id fun z => condDistrib (id : E → E) (hZ.mk Z₀) J z := by
  refine ⟨hZ, aemeasurable_id, (condDistrib id (hZ.mk Z₀) J).measurable.aemeasurable, Eventually.of_forall fun x => inferInstance, fun A B hA hB => ?_⟩
  have e1 : (hZ.mk Z₀ ⁻¹' A : Set E) =ᵐ[J] Z₀ ⁻¹' A := by
    filter_upwards [hZ.ae_eq_mk] with g hg
    refine propext ?_
    show hZ.mk Z₀ g ∈ A ↔ Z₀ g ∈ A
    rw [hg]
  have h1 := setLIntegral_preimage_condDistrib (μ := J) (X := hZ.mk Z₀) (Y := id) (s := B) hZ.measurable_mk aemeasurable_id hB hA
  have h2 : J {ω | Z₀ ω ∈ A ∧ id ω ∈ B} = J (hZ.mk Z₀ ⁻¹' A ∩ id ⁻¹' B) := measure_congr (e1.symm.inter (ae_eq_refl _))
  rw [h2, ← h1, ← Measure.restrict_congr_set e1]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hZ.ae_eq_mk] with g hg
  rw [← hg]

/-- **The average over the record**: the cells of the band are independent and critical, and the pieces of the path are their chords. -/
theorem mix_cells (hD : DetStep) {K : ℝ} (hK : narrow K) {z : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} {i j : ℕ} {h : PlaneField}
    (S : Smp (hst K z L R h i j) F C Z) {q : ℂ} (hq : (hst K z L R h i j).q = q)
    (hcode : ∀ B ∈ N47_2Fin.gaps (bnk (hst K z L R h i j)), ∃ n e, Cde (hst K z L R h i j) n e ∧ e.cham = B)
    {ρ : Measure PlaneField} [IsProbabilityMeasure ρ] (hG : AEMeasurable (fun h => (hst K z L R h i j).g) ρ) {X₁ : HField → Curve} (hX₁ : Measurable X₁)
    {η : PlaneField → Measure PlaneField} [∀ h, IsProbabilityMeasure (η h)]
    (hp : ∀ᵐ h' ∂ρ, ((∃ F C, Smp (hst K z L R h' i j) F C (geometricBanks K .bare q (hst K z L R h' i j).g)) ∧ (hst K z L R h' i j).q = q ∧
        Fib (hst K z L R h' i j) (fun h => hst K z L R h i j) (η h') ∧ fullLift K .bare q (hst K z L R h' i j).g = X₁ (hst K z L R h' i j).g) ∧
      (∀ᵐ h'' ∂η h', (∃ F C, Smp (hst K z L R h'' i j) F C (geometricBanks K .bare q (hst K z L R h'' i j).g)) ∧ (hst K z L R h'' i j).q = q ∧
        Fib (hst K z L R h'' i j) (fun h => hst K z L R h i j) (η h'') ∧ fullLift K .bare q (hst K z L R h'' i j).g = X₁ (hst K z L R h'' i j).g) ∧
      geometricBanks K .bare q (hst K z L R h' i j).g = Z)
    (hGη : ∀ᵐ h' ∂ρ, AEMeasurable (fun h => (hst K z L R h i j).g) (η h'))
    (hav : ∀ B, MeasurableSet B → ρ.map (fun h => (hst K z L R h i j).g) B = ∫⁻ h', (η h').map (fun h => (hst K z L R h i j).g) B ∂ρ) :
    ∃ e, coverGraphs K .bare q Z e (ρ.map fun h => (hst K z L R h i j).g) := by
  subst hq
  set d := hst K z L R h i j with hd
  let G : PlaneField → HField := fun h => (hst K z L R h i j).g
  have hsp : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty RoundCell := ⟨⟨id, fun _ _ => 0, ⟨fun _ => 0, ∅⟩⟩⟩
  have hch : ∀ T ∈ Z.disks, ∃ c, Val d Z T c := fun T hT => by
    obtain ⟨x, hx⟩ := exists_src S hcode hT
    obtain ⟨c, -, -, h1, -⟩ := S.con T hT x hx
    exact ⟨c, h1⟩
  choose! e he using hch
  have hm : ∀ T ∈ Z.disks, Measurable ((e T).coverField K d.q) := fun T hT => S.meas hT (he T hT)
  have hcf : ∀ T ∈ Z.disks, ContinuousOn (e T).f (closure half) := fun T hT => (he T hT).1.1.1.1.1.2
  -- the law given the record
  have hfib : ∀ᵐ h' ∂ρ, coverFields K .bare d.q Z e ((η h').map G) ∧ ∀ T ∈ Z.disks, ∀ᵐ h'' ∂η h',
      T.piece (X₁ (G h'')) = (Gc K ((e T).coverField K d.q (G h''))).map ((e T).f ∘ exchange) := by
    filter_upwards [hp, hGη] with h' ⟨⟨⟨F', C', S'⟩, b1, b2, _⟩, b3, b4⟩ b5
    rw [b4] at S'
    have hv : ∀ T ∈ Z.disks, Val (hst K z L R h' i j) Z T (e T) := fun T hT => by
      have := he T hT
      unfold Val at this ⊢
      rw [b1]; exact this
    obtain ⟨k1, k2⟩ := fib_law hD (d := hst K z L R h' i j) hK S' hv b2 (b3.mono fun h'' ⟨⟨F₂, C₂, S₂⟩, _⟩ => ⟨F₂, C₂, _, S₂⟩)
      (b3.mono fun h'' hh => hh.2.1.trans b1.symm) b5
    rw [b1] at k1 k2
    refine ⟨k1, fun T hT => ?_⟩
    filter_upwards [k2 T hT, b3] with h'' c1 c2
    have e1 : pth (hst K z L R h'' i j) = X₁ (G h'') := by
      rw [← c2.2.2.2]; exact congrArg (fun v => fullLift K .bare v (hst K z L R h'' i j).g) c2.2.1
    rw [← e1]; exact c1
  have hF : coverFields K .bare d.q Z e (ρ.map G) := N66_1Fin.mix hm (hfib.mono fun h' hh => hh.1) fun A hA => (hav A hA).symm
  have hcr : ∀ T ∈ Z.disks, ((e T).b.innerWord K).field K = Jc K := fun T hT => (crit_field hK (he T hT).1.2.2.2.1 (he T hT).2).1
  have hl : ∀ T ∈ Z.disks, HasLawOn (ρ.map G) ((e T).coverField K d.q) (Jc K) := fun T hT => hcr T hT ▸ (hF.1 T hT).2
  have hhalf := Gc_half hK
  -- the pieces
  have hchd : ∀ T ∈ Z.disks, ∀ᵐ g ∂ρ.map G, T.piece (X₁ g) = mapOn ((e T).f ∘ exchange) (closure half) (Gc K ((e T).coverField K d.q g)) := fun T hT => by
    have hE := meas_chd (C := T) (hm T hT) (hcf T hT) hX₁
    rw [ae_iff]
    refine (hav _ hE.compl).trans ((lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp))
    filter_upwards [hfib, hGη] with h' ⟨k1, k2⟩ k3
    have k4 : HasLawOn ((η h').map G) ((e T).coverField K d.q) (Jc K) := hcr T hT ▸ (k1.1 T hT).2
    have k5 : ∀ᵐ g ∂(η h').map G, (Gc K ((e T).coverField K d.q g)).trace ⊆ closure half := by
      rw [← k4.2] at hhalf
      exact ae_of_ae_map k4.1 hhalf
    refine (Measure.map_apply_of_aemeasurable k3 hE.compl).trans ?_
    refine ae_iff.1 ?_
    filter_upwards [k2 T hT, ae_of_ae_map k3 k5] with h'' c1 c2
    show T.piece (X₁ (G h'')) = _
    rw [mapOn_eq c2]; exact c1
  have hX : ∀ᵐ g ∂ρ.map G, fullLift K .bare d.q g = X₁ g := N47_2FinLaw.ae_map_of_ae' hG (hp.mono fun h' hh => hh.1.2.2.2)
  refine ⟨e, graphs_of hK (N57_2Fin.disks_count (N47_2Fin.pre_of_ordered S.is.ord)) (fun T hT => ⟨(he T hT).1, (he T hT).2, hl T hT, ?_⟩) hF.2⟩
  have k5 := hhalf
  rw [← (hl T hT).2] at k5
  filter_upwards [hchd T hT, hX, ae_of_ae_map (hl T hT).1 k5] with g c1 c2 c3
  rw [c2, c1, mapOn_eq c3]

/-- **`LawStep` from its parts.** The steps which are proved elsewhere are hypotheses here, to keep the imports small. -/
theorem lawStep_of (h1 : LaterStep) (h2 : InnerStep) (h3 : DetStep) (h4 : KerStep) (hb : BandForm) (hs : SiteStep) (hr : ResStep) (hp : PathStep)
    (hc : CovStep) : LawStep := by
  intro I hgeo K z L R hK hR
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  have hsmp : ∀ᵐ h ∂plaw (sd (dual K)), (hst K z L R h i j).clean → ∃ F C Z, Smp (hst K z L R h i j) F C Z :=
    (smp_ae h1 h2 hb hs hr hp hc I K z L R hK hR).mono fun h hh => hh i j
  filter_upwards [hgeo K z L R hK hR, h4 I _ K z L R hK hR i j hsmp] with h₀ a1 a2 hcl
  obtain ⟨P, S, _, _, V, η, hP, hη, hV, hdis, hlaw, hgood⟩ := a2 hcl
  obtain ⟨hZ, hX, hsh⟩ := a1 i j hcl
  set q := (hst K z L R h₀ i j).q
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hsp : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have hne : Nonempty HField := ⟨0⟩
  have hnp : Nonempty PlaneField := ⟨0⟩
  have hprob : IsProbabilityMeasure (Word.bare.field K) := N15_8Fin.isProb_field K _
  let D : PlaneField → Host := fun h => hst K z L R h i j
  let G : PlaneField → HField := fun h => (D h).g
  have hlaw' : HasLawOn P G (Word.bare.field K) := hlaw
  let Z₀ : HField → BankPair := geometricBanks K .bare q
  let X₀ : HField → Curve := fullLift K .bare q
  have hnb : Nonempty BankPair := ⟨Z₀ 0⟩
  have hZ' : AEMeasurable Z₀ (Word.bare.field K) := hZ
  have hX' : AEMeasurable X₀ (Word.bare.field K) := hX
  set X₁ := hX'.mk X₀
  have hX₁ : Measurable X₁ := hX'.measurable_mk
  have eX : ∀ᵐ h ∂P, X₀ (G h) = X₁ (G h) := ae_of_ae_map hlaw'.1 (by rw [hlaw'.2]; exact hX'.ae_eq_mk)
  -- the good samples
  let p : PlaneField → Prop := fun h => (∃ F C, Smp (D h) F C (Z₀ (G h))) ∧ (D h).q = q ∧ Fib (D h) D (η (V h)) ∧ X₀ (G h) = X₁ (G h)
  have hp' : ∀ᵐ h ∂P, p h := by
    filter_upwards [hgood, eX] with h ⟨b1, b2, b3, b4⟩ b5
    obtain ⟨F, C, Z, S'⟩ := b1 b2
    have e : Z = geometricBanks (D h).K .bare (D h).q (D h).g := by
      have k1 : properShape (D h).K .bare (D h).q (D h).g (geometricBanks (D h).K .bare (D h).q (D h).g) := Classical.epsilon_spec ⟨Z, S'.band.bnd.shape⟩
      obtain ⟨m1, -, -, -, ⟨m2, m3, -⟩, -⟩ := S'.band.bnd.shape
      obtain ⟨-, -, -, -, ⟨n2, n3, -⟩, -⟩ := k1
      exact N57_2Fin.banks_eq m2 n2 rfl rfl m1.2.1 (m3.trans n3.symm)
    have e' : Z = Z₀ (G h) := by rw [e]; exact congrArg (fun v => geometricBanks K .bare v (G h)) b3
    exact ⟨⟨F, C, e' ▸ S'⟩, b3, b4, b5⟩
  have hker := ker_ae hV hdis hp'
  have hdet : ∀ᵐ h ∂P, ∀ᵐ h' ∂η (V h), Z₀ (G h') = Z₀ (G h) := by
    filter_upwards [hp', hker] with h ⟨⟨F, C, S₁⟩, _, b1, _⟩ b2
    filter_upwards [b2, b1.same] with h' ⟨⟨F', C', S₂⟩, _, _, _⟩ b3
    exact (h3 _ _ F F' C C' _ _ hK S₁.clean S₂.clean S₁.site S₂.site S₁.res S₂.res S₁.tame b3 S₁.fra S₂.fra S₁.band S₂.band).2.2
  refine ⟨_, given_mk hZ', ?_⟩
  set Z₁ := hZ'.mk Z₀
  have eZ : ∀ᵐ h ∂P, Z₀ (G h) = Z₁ (G h) := ae_of_ae_map hlaw'.1 (by rw [hlaw'.2]; exact hZ'.ae_eq_mk)
  show ∀ᵐ x ∂(Word.bare.field K).map Z₀, ∃ e, coverGraphs K .bare q x e (condDistrib (id : HField → HField) Z₁ (Word.bare.field K) x)
  refine N47_2FinLaw.ae_map_of_ae' hZ' ?_
  have hfin : ∀ᵐ h ∂P, ∃ e, coverGraphs K .bare q (Z₀ (G h)) e (condDistrib (id : HField → HField) Z₁ (Word.bare.field K) (Z₀ (G h))) := by
    filter_upwards [avg hV hdis hlaw' hZ' (hp'.and hker) hdet, hp', eZ] with h ⟨ρ, r1, r2, r3, r4, r5, r6⟩ g1 g6
    obtain ⟨⟨F, C, S₁⟩, g2, g3, -⟩ := g1
    rw [g6, show condDistrib (id : HField → HField) Z₁ (Word.bare.field K) (Z₁ (G h)) = ρ.map G from r3, ← g6]
    exact mix_cells h3 hK S₁ g2 g3.code r2 hX₁ (r4.mono fun h' b => ⟨b.1.1, b.1.2, b.2⟩) r5 r6
  have h5 := N47_2FinLaw.ae_map_of_ae' hlaw'.1 (p := fun g => ∃ e, coverGraphs K .bare q (Z₀ g) e
    (condDistrib (id : HField → HField) Z₁ (Word.bare.field K) (Z₀ g))) hfin
  rwa [hlaw'.2] at h5

end IGBlueprint.Lib.N50_2Fin
