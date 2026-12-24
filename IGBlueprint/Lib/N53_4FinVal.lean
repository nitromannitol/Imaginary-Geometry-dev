import IGBlueprint.Lib.N53_4FinSrv
import IGBlueprint.Lib.N34_5FinAsmV
import IGBlueprint.Lib.N4_6FieldRead

/-!
# Node 53.4: the survey is valid and passes the tests: step 6

`Sur.exterior`: the section outside a compact set of the domain. `Sur.valid`, `Sur.proj`, `Sur.given`: the clauses of 34.2. `srvStep`: step 6.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N53_4Fin

open scoped IGBlueprint.Lib.N46_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N46_2Fin (out outer)
open IGBlueprint.Lib.N34_5Fin (rec_ac rec_map rec_congr meas_none meas_opt meas_some)
open IGBlueprint.Lib.N34_5Fin.Rea (rec_comp)
open IGBlueprint.Lib.N34_5Fin.Edg (recovers_code meas_cd cd_inj)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)
open IGBlueprint.Lib.N46_3Fin (dat meas_dat std_wp ext_r r_pos rep_back)

variable {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList} {i j l : ℕ} {h : WPField p.r}

/-- The field at a visit, in the section of the pin outside. -/
abbrev Fj (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) (j : ℕ) (h : WPField p.r) : PlaneField := (lowVisits K G p z).realField j h

theorem field_eq (hp : p.sector K) (j : ℕ) (h : WPField p.r) : (srv K G p z).field j h = Fj K G p z j h := by
  show shift (reduceField (p.exteriorSeed K).r h.rep).rep (((lowVisits K G p z).pin h j : ℝ) * (p.exteriorSeed K).r) =
    shift h.rep (((lowVisits K G p z).pin h j : ℝ) * p.r)
  rw [rep_back (r_pos hp) (ext_r hp), ext_r hp]

theorem part_eq (hp : p.sector K) (j : ℕ) (h : WPField p.r) (B : Window) :
    (reduceField (p.exteriorSeed K).r h.rep).part B = reduceField (p.exteriorSeed K).r (restrictField B (Fj K G p z j h)) := by
  show reduceField _ (restrictField B (reduceField (p.exteriorSeed K).r h.rep).rep) =
    reduceField _ (restrictField B (shift h.rep (((lowVisits K G p z).pin h j : ℝ) * p.r)))
  rw [rep_back (r_pos hp) (ext_r hp), N29_12Fin.restrict_shift le_top, ext_r hp]
  exact Quot.sound ⟨_, rfl⟩

/-! ### Charts which agree on the disk -/

theorem logAt_same {f g : ℂ → ℂ} (h : EqOn f g D) (a b : ℂ) : logAt D f a b = logAt D g a b := by
  unfold logAt
  congr 1; funext u
  exact propext (and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x hx => by rw [h hx])

theorem logs_same {f g : ℂ → ℂ} (h : EqOn f g D) (t : ℝ) : logRatio D f t = logRatio D g t ∧ logDeriv D f t = logDeriv D g t := by
  have hd : EqOn (deriv f) (deriv g) D := h.deriv Metric.isOpen_ball
  refine ⟨logAt_same (fun x hx => ?_) _ _, logAt_same hd _ _⟩
  by_cases h0 : x = 0
  · simp only [h0, ite_true]; exact hd (Metric.mem_ball_self one_pos)
  · simp only [h0, ite_false]; rw [h hx]

/-- **The field of the chain is the reading of the view.** -/
theorem chart_read (hp : p.sector K) (A : At K G p z j h) {o : OuterView} {s : ℝ}
    (hs : o.time = s) (ho : normalizedDisk (win ((strp K p h).regionAt s)) o.time o.f) (T : PlaneField) :
    (chn K G p z h).diskField (p.exteriorSeed K) s T = o.read p T := by
  subst hs
  have h1 := (N46_3Fin.chain_f (w := drv (strp K p h)) (v := sep (strp K p h)) A.fil.clock o.time).1
  have e : EqOn (localCoord ((chn K G p z h).f o.time)) (localCoord o.f) D := fun w hw => congrArg value (N46_3Fin.chart_same ho h1 hw)
  obtain ⟨e1, e2⟩ := logs_same e (-o.time)
  have hc : (p.exteriorSeed K).σ = -p.σ := by
    show chi K = -chi p.q
    rw [hp.2.1, N41_1Fin.chi_dual (by linarith [hp.1]), neg_neg]
  have ha : (p.exteriorSeed K).a = p.A := by
    show 2 * (p.exteriorSeed K).σ + ((p.exteriorSeed K).r / fullTurn - (p.exteriorSeed K).σ) = p.r / fullTurn - p.σ
    rw [ext_r hp, hc]; ring
  unfold Inward.diskField OuterView.read
  dsimp only
  rw [e1, e2]
  refine N4_6FieldRead.pullAdd_congr_on _ (fun w hw => e (interior_subset hw)) fun u _ => ?_
  show (p.exteriorSeed K).a * _ + p.b * _ - (p.exteriorSeed K).σ * _ = _
  rw [ha, hc]; ring

namespace Sur
variable (S : Sur K G p z) (V : ViewStep)
include S

theorem f_aem (j : ℕ) : AEMeasurable (Fj K G p z j) (Qi K G p z j) := (S.env.dom j).1

theorem finQ (j : ℕ) : IsFiniteMeasure (Qi K G p z j) := nu_self (K := K) (G := G) (p := p) (z := z) j ▸ S.fin j j

theorem dom_aem (j : ℕ) : AEMeasurable (Dm K G p z j) (Qi K G p z j) :=
  (measurable_fst.comp measurable_snd).comp_aemeasurable (N34_5Fin.Recovers.meas (S.ext j))

include V in
/-- **The section outside a compact set of the domain.** -/
theorem exterior (j : ℕ) : (srv K G p z).exterior (Qi K G p z j) j := by
  intro W
  have hr' : 0 < (p.exteriorSeed K).r := by rw [ext_r S.env.sector]; exact S.hr
  set B : Window := win (closure (points W))ᶜ with hB
  set I : Set (WPField p.r) := {h | insideCompactly W ((chn K G p z h).U (clk K G p z h (tm K G p z j h)))} with hI
  set Q := Qi K G p z j with hQ
  have hfQ : IsFiniteMeasure Q := S.finQ j
  have hac : Q.restrict I ≪ Q := Measure.restrict_le_self.absolutelyContinuous
  have hdm : ∀ᵐ h ∂Q, (chn K G p z h).U (clk K G p z h (tm K G p z j h)) = Dm K G p z j h := (S.at_ae j).mono fun h A => A.fil.target A.act
  have hIn : NullMeasurableSet I Q := by
    have hm : AEMeasurable (Dm K G p z j) Q := S.dom_aem j
    have h4 : NullMeasurableSet {h | insideCompactly W (Dm K G p z j h)} Q := by
      by_cases hc : IsCompact (closure (points W))
      · have h3 := hm.nullMeasurableSet_preimage (N2_3.measurableSet_subset_window hc)
        convert h3 using 1
        ext g; exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩
      · have : {h | insideCompactly W (Dm K G p z j h)} = ∅ := eq_empty_of_forall_notMem fun h h3 => hc h3.1
        rw [this]; exact MeasurableSet.empty.nullMeasurableSet
    exact h4.congr (hdm.mono fun h e => propext (by show insideCompactly W _ ↔ insideCompactly W _; rw [e]))
  have hP : AEMeasurable (fun g : WPField p.r => (reduceField (p.exteriorSeed K).r g.rep).part B) (Q.restrict I) := by
    have h3 : Measurable (fun x : WPField (p.exteriorSeed K).r => reduceField (p.exteriorSeed K).r (restrictField B x.rep)) :=
      (show Measurable (reduceField (U := B) (p.exteriorSeed K).r) from fun _ hs => hs).comp
        ((N25_2.measurable_restrictField le_top).comp (N21_2.measurable_rep hr'))
    exact (h3.comp ((N21_2.measurable_reduce _).comp (N21_2.measurable_rep S.hr))).aemeasurable
  have hF : AEMeasurable (fun g : WPField p.r => ((rc K G p z j g).2.2.2, (reduceField (p.exteriorSeed K).r g.rep).part B)) (Q.restrict I) :=
    ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp_aemeasurable ((S.rec_aem j).mono_ac hac)).prodMk hP
  have hG : AEMeasurable (fun g => restrictField B (Fj K G p z j g)) (Q.restrict I) :=
    (N25_2.measurable_restrictField le_top).comp_aemeasurable ((S.f_aem j).mono_ac hac)
  have hsB := LQGMetric.standardBorelSpace_distOn B
  have key : Recovers (Q.restrict I) (fun g : WPField p.r => ((rc K G p z j g).2.2.2, (reduceField (p.exteriorSeed K).r g.rep).part B))
      (fun g => restrictField B (Fj K G p z j g)) := by
    have hD : ∀ᵐ g ∂Q.restrict I, g ∈ {g | At K G p z j g ∧ closure (points W) ⊆ points (Dm K G p z j g)} := by
      filter_upwards [hac.ae_le (S.at_ae j), hac.ae_le hdm, ae_restrict_mem₀ hIn] with g a b c
      refine ⟨a, ?_⟩
      have c2 := c.2
      rw [b] at c2; exact c2
    refine recovers_code (S' := IGBlueprint.Fld B) (a := id) (b := id) measurable_id measurable_id (fun _ => rfl) (meas_cd hr') (cd_inj hr')
      (std_wp S.hr _) hF hG hD ?_
    rintro g ⟨a1, a2⟩ g' - he
    have h2 := congrArg Prod.snd he
    simp only [part_eq (G := G) (z := z) S.env.sector j] at h2
    exact N46_3Fin.edge_inj a1.site a2 (congrArg Prod.fst he) h2
  have hZ := (N34_5Fin.Recovers.meas (S.read_Zs V j)).mono_ac hac
  have h2 := hZ.prodMk hP
  have hm : Measurable fun y : (ℝ × Option Rec × CircleWord) × ModField B (p.exteriorSeed K).r => ((dat y.1).2.2.2, y.2) :=
    ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp (meas_dat.comp measurable_fst)).prodMk measurable_snd
  refine rec_congr (Recovers.trans (rec_map h2 hm) key) (Eventually.mono (hac.ae_le (S.Z_ae j)) fun g h => ?_) (ae_of_all _ fun g => ?_)
  · exact Prod.ext h.symm rfl
  · show _ = restrictField B ((srv K G p z).field j g)
    rw [field_eq S.env.sector]

include V in
/-- **The survey is valid.** -/
theorem valid : (srv K G p z).valid (wpField p.r) := by
  refine ⟨N48_4Fin.reduce_law S.hr (ext_r S.env.sector).symm, ?_, fun j => ⟨(S.env.vis j).congr (S.act_ae j).symm, ?_⟩⟩
  · filter_upwards [S.fil] with g H
    refine ⟨H.chain, fun u _ t ht hut => ?_⟩
    obtain ⟨j, h1, h2⟩ := H.dense ht hut
    exact ⟨j, H.visit.1.2 h1, h2⟩
  have hZs : ∀ᵐ g ∂Qi K G p z j, Zc K G p z j g = (srv K G p z).Z j g := (S.Z_ae j).mono fun _ h => h.symm
  have hz := S.read_back V j
  have hf : Fj K G p z j = (srv K G p z).field j := funext fun g => (field_eq S.env.sector j g).symm
  dsimp only
  rw [S.law_eq j]
  refine ⟨(N34_5Fin.Recovers.meas (S.read_Zs V j)).congr hZs, hf ▸ S.f_aem j, S.exterior V j, ?_, fun i => ?_, fun t => ?_, ae_of_all _ fun g i _ => rfl⟩
  · exact rec_congr (Recovers.trans hz (S.read_record V j)) hZs (ae_of_all _ fun _ => rfl)
  · have h1 := S.old V j i
    have hG : Measurable fun o : Option ((ℝ × Option Rec × CircleWord) × ℤ) =>
        o.elim (none : Option ((ℝ × Option Rec × CircleWord) × ℤ × ℤ)) fun a => some (a.1, a.2, a.2) :=
      meas_opt (meas_some.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_snd)))
    refine rec_congr (Recovers.trans hz (Recovers.trans h1 (rec_map (N34_5Fin.Recovers.meas h1) hG))) hZs ?_
    filter_upwards [S.at_ae j] with g A
    show _ = if (chn K G p z g).occurs (z i) ∧ tm K G p z i g ≤ tm K G p z j g then
      some ((srv K G p z).Z i g, (lowVisits K G p z).pin g i - (lowVisits K G p z).pin g j, (lowVisits K G p z).pin g i - (lowVisits K G p z).pin g j) else none
    by_cases h5 : (chn K G p z g).occurs (z i) ∧ tm K G p z i g ≤ tm K G p z j g
    · have h7 := A.fil.visit.1.1 h5.1
      have h6 : g ∈ Er K G p z j i := A.er h7 h5.2
      simp only [ite_eq_left h5, ite_eq_left h6, Option.elim_some]
      rw [Z_eq ⟨A.fil, h7⟩]
    · have h6 : g ∉ Er K G p z j i := fun h => h5 ⟨A.fil.visit.1.2 h.2.1, (A.fil.prior_iff A.act h.2.1).2 h.2⟩
      simp only [ite_eq_right h5, ite_eq_right h6, Option.elim_none]
  · obtain ⟨F, hF, hFe⟩ := S.read_hst V j t
    have hac : (Qi K G p z j).restrict {g | t ≤ tm K G p z j g} ≪ Qi K G p z j := Measure.restrict_le_self.absolutelyContinuous
    have hn : NullMeasurableSet {g | t ≤ tm K G p z j g} (Qi K G p z j) := nullMeasurableSet_le aemeasurable_const (S.tm_aem j)
    have h1 := (ae_restrict_iff'₀ hn).2 hFe
    have h2 := rec_ac hz hac
    exact rec_congr (Recovers.trans h2 (rec_map (N34_5Fin.Recovers.meas h2) hF)) (hac.ae_le hZs) h1

include V in
/-- **The projection test.** -/
theorem proj (j : ℕ) : ∃ X : WPField p.r → PlaneField, Measurable X ∧ X =ᵐ[Qi K G p z j] (srv K G p z).field j ∧
    ProjectionTest (Qi K G p z j) (readSigma (Qi K G p z j) ((srv K G p z).Z j)) X 0
      (fun x => ((srv K G p z).e x).survivor ((srv K G p z).time j x)) := by
  have hfQ : IsFiniteMeasure (Qi K G p z j) := S.finQ j
  obtain ⟨h1, -, h2, -⟩ := S.env.dom j
  have hf : Fj K G p z j = (srv K G p z).field j := funext fun g => (field_eq S.env.sector j g).symm
  have hZs : ∀ᵐ g ∂Qi K G p z j, Zc K G p z j g = (srv K G p z).Z j g := (S.Z_ae j).mono fun _ h => h.symm
  have hs : readSigma (Qi K G p z j) (rc K G p z j) = readSigma (Qi K G p z j) ((srv K G p z).Z j) :=
    (N34_5Fin.sigma_eq (S.read_Zs V j) (S.read_back V j)).trans (N42_1Fin.readSigma_congr hZs)
  refine ⟨h1.mk _, h1.measurable_mk, by rw [← hf]; exact h1.ae_eq_mk.symm, ?_⟩
  have h3 := N46_2Fin.version_of_test (N42_1Fin.readSigma_le _) h2 h1.measurable_mk h1.ae_eq_mk.symm
  rw [← hs]
  intro n v hv u
  filter_upwards [h3 n v hv u, S.at_ae j] with g a A b
  refine a fun i => (b i).trans ?_
  show points ((chn K G p z g).U (clk K G p z g (tm K G p z j g))) ⊆ points (Dm K G p z j g)
  rw [show (chn K G p z g).U (clk K G p z g (tm K G p z j g)) = Dm K G p z j g from A.fil.target A.act]

omit S in
theorem chart_at (hp : p.sector K) (A : At K G p z j h) {o : OuterView} (a1 : o.time = clk K G p z h (tm K G p z j h))
    (a2 : win ((strp K p h).regionAt o.time) = Dm K G p z j h) (a5 : N53_3Fin.valid G o (cutAt K G p z j h)) :
    o.read p (Fj K G p z j h) = (srv K G p z).chart j h := by
  have h7 := ((A.fil.fld.cone.2 ((lowVisits K G p z).pin h j)).2.2.2 j A.act).2.2.1
  have h8 := a5.2.2.1
  have h9 : N53_1Fin.dom G (cutAt K G p z j h) = win ((strp K p h).regionAt o.time) := h7.trans a2.symm
  rw [h9] at h8
  have h10 := chart_read hp A a1 (a1 ▸ h8) (Fj K G p z j h)
  rw [← h10, ← field_eq hp]
  rfl

/-- What the view of 53.3 gives at a visit. -/
structure Vw (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) (j : ℕ) (o : OuterView) (h : WPField p.r) : Prop where
  at' : At K G p z j h
  chart : o.read p (Fj K G p z j h) = (srv K G p z).chart j h
  word : CircleWord.reciprocal o.w o.v (p.exteriorSeed K).ρ = wrd K G p z j h
  mem : wrd K G p z j h ∈ N34_5Fin.Rcp (p.exteriorSeed K).ρ

include V in
omit S in
theorem vw_of (E : Env K G p z) (A : At K G p z j h) {o : OuterView} (h1 : N53_3Fin.valid G o (cutAt K G p z j h))
    (h2 : o.locates (cutAt K G p z j h)) : Vw K G p z j o h := by
  obtain ⟨hw, hv⟩ := A.fil.geo.marks
  obtain ⟨a1, a2, -, a4⟩ := V K G p z h E.narrow E.sector E.lab A.fil.fld A.fil.geo.valid _ hw j A.act o h1 h2
  have e := A.fil.view_clk A.act a1
  have b1 : o.w = (two K G p z j h).2.1 := by unfold two; rw [← e]; exact a2
  have b2 : o.v = (two K G p z j h).2.2 := by unfold two; rw [← e]; exact a4 _ hv
  refine ⟨A, chart_at E.sector A e a1 h1, by rw [b1, b2]; rfl, N34_5Fin.mem_rcp ?_⟩
  rw [show (two K G p z j h).2.1 - (two K G p z j h).2.2 = _ from add_sub_add_right_eq_sub _ _ _]
  exact (hv.1.2.2 (clk K G p z h (tm K G p z j h)) (mem_univ _)).1

include V in
/-- **The conditional law in the disk chart.** -/
theorem given (j : ℕ) : Given (Qi K G p z j) ((srv K G p z).Z j) ((srv K G p z).chart j)
    fun y => gffLaw dWin (y.2.2.harmonic (p.exteriorSeed K).q ((p.exteriorSeed K).C + (p.exteriorSeed K).P)) := by
  obtain ⟨o, M, -, -, h2, h3⟩ := S.env.rea j
  have hq := N46_3Fin.ext_good S.env.sector
  have hZs : ∀ᵐ g ∂Qi K G p z j, Zc K G p z j g = (srv K G p z).Z j g := (S.Z_ae j).mono fun _ h => h.symm
  have hv : ∀ᵐ h ∂Qi K G p z j, Vw K G p z j (o h) h := by
    filter_upwards [S.at_ae j, h2] with h A h4 using vw_of V S.env A h4.1 h4.2.1
  have h3' : Given (Qi K G p z j) (fun h => (rc K G p z j h, CircleWord.reciprocal (o h).w (o h).v (p.exteriorSeed K).ρ))
      (fun h => (o h).read p (Fj K G p z j h))
      (fun y => gffLaw dWin (y.2.harmonic (p.exteriorSeed K).q ((p.exteriorSeed K).C + (p.exteriorSeed K).P))) := h3
  have hF : Recovers (Qi K G p z j) (fun h => (rc K G p z j h, CircleWord.reciprocal (o h).w (o h).v (p.exteriorSeed K).ρ)) ((srv K G p z).Z j) :=
    rec_congr (Recovers.trans (rec_map h3'.1 measurable_fst) (S.read_Zs V j)) (ae_of_all _ fun _ => rfl) hZs
  exact N34_5Fin.given_word (K := fun a : CircleWord => gffLaw dWin (a.harmonic (p.exteriorSeed K).q ((p.exteriorSeed K).C + (p.exteriorSeed K).P)))
    (w := fun y : Rec × CircleWord => y.2) (w' := fun y : ℝ × Option Rec × CircleWord => y.2.2)
    (N34_5Fin.meas_rcp (p.exteriorSeed K).ρ) (N34_5Fin.kern_gff _ _ _ hq.1) (measurable_snd.comp measurable_snd) h3' hF
    (hv.mono fun h a => a.chart) ((hv.and hZs).mono fun h a => by rw [← a.2]; exact a.1.word) ((hv.and hZs).mono fun h a => by rw [← a.2]; exact a.1.mem)

end Sur

/-- **Step 6.** -/
theorem srvStep : SrvStep := by
  intro K G p z E hg hM V
  have S : Sur K G p z := ⟨E, hg, hM⟩
  refine ⟨S.valid V, fun j => ?_⟩
  dsimp only
  rw [S.law_eq j]
  exact ⟨S.proj V j, S.given V j⟩

end IGBlueprint.Lib.N53_4Fin
