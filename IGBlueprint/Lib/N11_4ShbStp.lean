import IGBlueprint.Lib.N11_4ShbInd

/-! # Node 11.4, the middle of a walk, `LawPart`: one more stroke

`Cx.ind`: `Lam j` is the law of the front of the walk and of the path after `j` strokes along which the walk goes. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Sdm (Pt Mode Env Ref see meas_see Rule Over Stroke strokeLaw)
open IGBlueprint.Lib.N11_4Rdm2 (ana_null)

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ} {G : Set (Curve × Curve)} {w : View → Wall} {φ : View → SphereMap} {r : Rule Ref} {F : Set (Ref × Curve)}
  {S : Env × Curve → Pt} {St : Kernel (Env × Curve) Curve} {v : View} {x y : Curve} {n : ℕ} {B : ℝ}

/-- The points where the rule draws on. -/
def lvS (r : Rule Ref) (v : View) : Set Fp := {q | (see (em v q).1, (em v q).2) ∈ r.Lv}

theorem meas_lvS : MeasurableSet (lvS r v) := ((meas_see.comp (meas_em v).fst).prodMk (meas_em v).snd) r.mLv

/-- The points where the first stroke at a boxed end begins. -/
def frS (Φ : Strand A) : Set Fp := {q | Boxed Φ.i Φ.a Φ.u ∧ q.2 = Curve.const q.1.1.finish}

theorem meas_frS : MeasurableSet (frS Φ) := (MeasurableSet.const _).inter (measurableSet_eq_fun measurable_snd (meas_const.comp measurable_fst.fst))

/-- The walks which go on with a stroke from a state of `T`; the data of the stroke are in `E`. -/
def Xs (Φ : Strand A) (S : Env × Curve → Pt) (v : View) (y : Curve) (T : Set Fp) (E : Set (Fp × Curve)) : Set Curve :=
  {c | Φ.Dep y c ∧ ∃ m σ, (Φ.front c, m) ∈ T ∧ Stroke Φ (S (em v (Φ.front c, m))) σ ∧ Goes Φ c (m.join σ) ∧ ((Φ.front c, m), σ) ∈ E}

/-- The kernel of the strokes. -/
def Sv (St : Kernel (Env × Curve) Curve) (v : View) : Kernel Fp Curve := St.comap (em v) (meas_em v)

/-- The departure is read from a beginning of the walk. -/
theorem dep_of (T : N11_4Sch.Site Φ Dm) {P Q : Curve} (h : P.Prefix Q) (hd : Φ.Dep y P) : Φ.Dep y Q := by
  have e := path_ext T.geo h hd.hit
  exact ⟨by rw [e]; exact hd.hit, fun hb => by rw [e]; exact hd.boxed hb, fun hb => by rw [e]; exact hd.flat hb, fun hb => by rw [e]; exact hd.twin hb⟩

theorem Cx.live (H : Cx Φ Dm G w φ r F S St v x y n B) {q : Fp} (h : em v q ∈ liveS Φ G w φ) : Live Φ (w v) (φ v) x y q.1 q.2 (S (em v q)) := by
  have h := H.sel _ h
  unfold LiveAt at h
  rwa [show N11_4Sdp.resX (em v q).1.1 = x from H.one.ex, show N11_4Sdp.resY Φ.i (em v q).1.1 = y from H.one.ey] at h

/-- Along almost every walk there is only one state of `T`. -/
theorem Cx.once (H : Cx Φ Dm G w φ r F S St v x y n B) (j : ℕ) {T : Set Fp} (hT : ∀ q ∈ T, em v q ∈ HS Φ G w φ r j ∧ em v q ∈ ptS Φ G w φ r) :
    ∀ᵐ c ∂wlk Φ (w v) (φ v), ∀ m m', (Φ.front c, m) ∈ T → Goes Φ c m → (Φ.front c, m') ∈ T → Goes Φ c m' → m = m' := by
  filter_upwards [H.nice] with c hN m m' h1 h2 h3 h4
  have hd := dep_of H.site h2 (H.live (hT _ h1).2.1).way.dep
  exact (hN hd).at_.uniq (hT _ h1).1.2 (hT _ h3).1.2 h2 h4

/-- The states of `T` for one mode. -/
theorem Cx.one_mode [IsFiniteKernel St] (H : Cx Φ Dm G w φ r F S St v x y n B) (j : ℕ) (ih : ∀ E, MeasurableSet E →
      wlk Φ (w v) (φ v) (Ps Φ G w φ r v y j E) = Lam Φ w φ r St v y j E) {T : Set Fp} (mT : MeasurableSet T) (hT : ∀ q ∈ T, em v q ∈ HS Φ G w φ r j ∧ em v q ∈ ptS Φ G w φ r)
    {μ : Mode} (hμ : MarkAt Φ x y (w v) (φ v) μ) (hm : ∀ q ∈ T, (S (em v q)).μ = μ) {E : Set (Fp × Curve)} (hE : MeasurableSet E) :
    wlk Φ (w v) (φ v) (Xs Φ S v y T E) = ∫⁻ q in T, Sv St v q {σ | (q, σ) ∈ E} ∂Lam Φ w φ r St v y j := by
  have := H.fin0
  have fS : IsFiniteKernel (Sv St v) := by unfold Sv; infer_instance
  have fL : IsFiniteMeasure (Lam Φ w φ r St v y j) := by unfold Lam; infer_instance
  refine hμ T (fun q => S (em v q)) (Sv St v) (Lam Φ w φ r St v y j) fS fL mT (fun q hq => ⟨?_, hm q hq, H.ker _ (hT q hq).2⟩) ?_ (fun E hE => ?_) E hE
  · exact H.live (hT q hq).2.1
  · exact H.once j hT
  · rw [← ih _ (mT.inter hE)]
    congr 1
    ext c
    constructor
    · rintro ⟨hd, m, h1, h2⟩; exact ⟨hd, m, (hT _ h1.1).1, h2, h1⟩
    · rintro ⟨hd, m, -, h2, h1⟩; exact ⟨hd, m, h1, h2⟩

/-- **The states of both modes together.** -/
theorem Cx.both [IsFiniteKernel St] (H : Cx Φ Dm G w φ r F S St v x y n B) (j : ℕ) (ih : ∀ E, MeasurableSet E →
      wlk Φ (w v) (φ v) (Ps Φ G w φ r v y j E) = Lam Φ w φ r St v y j E) {T : Set Fp} (mT : MeasurableSet T) (hT : ∀ q ∈ T, em v q ∈ HS Φ G w φ r j ∧ em v q ∈ ptS Φ G w φ r)
    {E : Set (Fp × Curve)} (hE : MeasurableSet E) :
    wlk Φ (w v) (φ v) (Xs Φ S v y T E) = ∫⁻ q in T, Sv St v q {σ | (q, σ) ∈ E} ∂Lam Φ w φ r St v y j := by
  have mode : ∀ q ∈ T, (q ∈ frS Φ → (S (em v q)).μ = .fresh) ∧ (q ∉ frS Φ → (S (em v q)).μ = .launch) := fun q hq => by
    rcases (H.live (hT q hq).2.1).mode with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, -⟩
    · exact ⟨fun _ => h1, fun h => absurd ⟨h2, h3⟩ h⟩
    · exact ⟨fun h => absurd h h2, fun _ => h1⟩
  have a1 := H.one_mode j ih (mT.inter meas_frS) (fun q hq => hT q hq.1) H.fresh (fun q hq => (mode q hq.1).1 hq.2) hE
  have a2 := H.one_mode j ih (mT.diff meas_frS) (fun q hq => hT q hq.1) H.launch (fun q hq => (mode q hq.1).2 hq.2) hE
  rw [← lintegral_inter_add_sdiff _ T (meas_frS (Φ := Φ)), ← a1, ← a2]
  let M : Set Curve := {c | Boxed Φ.i Φ.a Φ.u ∧ (Φ.front c, Curve.const (Φ.front c).1.finish) ∈ T}
  have mM : MeasurableSet M := (MeasurableSet.const _).inter
    (((meas_fr H.site).prodMk (meas_const.comp (meas_fr H.site).fst)) mT)
  rw [← measure_inter_add_sdiff (Xs Φ S v y T E) mM]
  have key : ∀ᵐ c ∂wlk Φ (w v) (φ v), ∀ m σ, (Φ.front c, m) ∈ T → Stroke Φ (S (em v (Φ.front c, m))) σ → Goes Φ c (m.join σ) → c ∈ M → (Φ.front c, m) ∈ frS Φ := by
    filter_upwards [H.nice, H.once j hT] with c hN h0 m σ h1 h2 h3 hM
    have hl := H.live (hT _ h1).2.1
    have hc := stroke_cut' H.site H.one.spot.bd.bed hl h2
    have h4 : (Φ.path c).finish = m.start := (front_path H.site.geo c).2.symm.trans hl.link.symm
    have h5 : Goes Φ c m := goes_pre H.site.geo h4 (N10_9Fin.prefix_join hc.start.symm) h3
    have hd := dep_of H.site h5 hl.way.dep
    exact ⟨hM.1, h0 m _ h1 h5 hM.2 ((hN hd).box hM.1)⟩
  congr 1
  · refine measure_congr ?_
    filter_upwards [key] with c hk
    refine propext ⟨?_, ?_⟩
    · rintro ⟨⟨hd, m, σ, h1, h2, h3, h4⟩, hM⟩
      exact ⟨hd, m, σ, ⟨h1, hk m σ h1 h2 h3 hM⟩, h2, h3, h4⟩
    · rintro ⟨hd, m, σ, ⟨h1, h5⟩, h2, h3, h4⟩
      refine ⟨⟨hd, m, σ, h1, h2, h3, h4⟩, h5.1, ?_⟩
      have e : m = Curve.const (Φ.front c).1.finish := h5.2
      show (_, _) ∈ T
      rw [← e]; exact h1
  · refine measure_congr ?_
    filter_upwards [key] with c hk
    refine propext ⟨?_, ?_⟩
    · rintro ⟨⟨hd, m, σ, h1, h2, h3, h4⟩, hM⟩
      refine ⟨hd, m, σ, ⟨h1, fun h5 => hM ⟨h5.1, ?_⟩⟩, h2, h3, h4⟩
      have e : m = Curve.const (Φ.front c).1.finish := h5.2
      show (_, _) ∈ T
      rw [← e]; exact h1
    · rintro ⟨hd, m, σ, ⟨h1, h5⟩, h2, h3, h4⟩
      exact ⟨⟨hd, m, σ, h1, h2, h3, h4⟩, fun hM => h5 (hk m σ h1 h2 h3 hM)⟩

/-- A Borel set of states of full measure. -/
theorem Cx.full [IsFiniteKernel St] (H : Cx Φ Dm G w φ r F S St v x y n B) (j : ℕ) : ∃ T : Set Fp, MeasurableSet T ∧
    (∀ q ∈ T, em v q ∈ HS Φ G w φ r j ∧ em v q ∈ ptS Φ G w φ r) ∧ Lam Φ w φ r St v y j (lvS r v \ T) = 0 := by
  have := H.fin0
  have fL : IsFiniteMeasure (Lam Φ w φ r St v y j) := by unfold Lam; infer_instance
  have aA : Ana {q : Fp | em v q ∈ HS Φ G w φ r j ∧ em v q ∈ ptS Φ G w φ r} := ((H.aH j).inter H.aP).preimage (meas_em v)
  obtain ⟨T, h1, mT, h2⟩ := (ana_null aA (Lam Φ w φ r St v y j)).exists_measurable_subset_ae_eq
  refine ⟨T, mT, fun q hq => h1 hq, ?_⟩
  refine measure_mono_null (fun q hq => ?_) (measure_union_null (H.good j) (ae_le_set.1 h2.symm.le))
  by_cases hA : em v q ∈ HS Φ G w φ r j ∧ em v q ∈ ptS Φ G w φ r
  · exact Or.inr ⟨hA, hq.2⟩
  · exact Or.inl fun h => hA ⟨h.1, h.2 hq.1⟩

/-- The law after one more stroke. -/
theorem Lam_succ [IsFiniteKernel St] (H : Cx Φ Dm G w φ r F S St v x y n B) (j : ℕ) {T : Set Fp} (mT : MeasurableSet T)
    (hT : ∀ q ∈ T, em v q ∈ HS Φ G w φ r j ∧ em v q ∈ ptS Φ G w φ r) (h0 : Lam Φ w φ r St v y j (lvS r v \ T) = 0) {E : Set Fp} (hE : MeasurableSet E) :
    Lam Φ w φ r St v y (j + 1) E =
      ∫⁻ q in T, Sv St v q {σ | (q, σ) ∈ {p : Fp × Curve | (p.1.1, r.nx ((see (em v p.1).1, p.1.2), p.2)) ∈ E}} ∂Lam Φ w φ r St v y j := by
  have := H.fin0
  set R := r.pull see meas_see
  have fK : IsFiniteKernel ((R.step St).comap (em v) (meas_em v)) := by infer_instance
  have mg : Measurable fun q : Fp => R.step St (em v q) {m' | (q.1, m') ∈ E} :=
    Kernel.measurable_kernel_prodMk_left (κ := (R.step St).comap (em v) (meas_em v)) (t := {p : Fp × Curve | (p.1.1, p.2) ∈ E})
      ((measurable_fst.fst.prodMk measurable_snd) hE)
  have e1 : Lam Φ w φ r St v y (j + 1) E = ∫⁻ q, R.step St (em v q) {m' | (q.1, m') ∈ E} ∂Lam Φ w φ r St v y j := by
    unfold Lam
    rw [Measure.compProd_apply hE, Measure.lintegral_compProd mg]
    refine lintegral_congr fun u => ?_
    exact R.run_succ_set St j (v, u) (measurable_prodMk_left hE)
  rw [e1, ← lintegral_indicator mT]
  refine lintegral_congr_ae ?_
  have h1 : ∀ᵐ q ∂Lam Φ w φ r St v y j, ¬q ∈ lvS r v \ T := measure_eq_zero_iff_ae_notMem.1 h0
  filter_upwards [h1] with q hq
  by_cases hq' : q ∈ T
  · rw [indicator_of_mem hq']
    have hl : em v q ∈ R.Lv := (hT q hq').2.2.2.1
    have m0 : Measurable fun σ : Curve => R.nx (em v q, σ) := R.mnx.comp measurable_prodMk_left
    show R.step St (em v q) _ = _
    rw [R.step_live St hl]
    exact Measure.map_apply m0 (measurable_prodMk_left hE)
  · rw [indicator_of_notMem hq']
    have hl : em v q ∉ R.Lv := fun h => hq ⟨h, hq'⟩
    show R.step St (em v q) _ = _
    rw [R.step_dead St hl]; rfl

/-- **The law of the path after `j` strokes.** -/
theorem Cx.ind [IsFiniteKernel St] (H : Cx Φ Dm G w φ r F S St v x y n B) : ∀ (j : ℕ) (E : Set Fp), MeasurableSet E →
    wlk Φ (w v) (φ v) (Ps Φ G w φ r v y j E) = Lam Φ w φ r St v y j E
  | 0, _, hE => H.ind0 hE
  | j + 1, E, hE => by
    have ih := H.ind j
    obtain ⟨T, mT, hT, h0⟩ := H.full j
    have mE : MeasurableSet {p : Fp × Curve | (p.1.1, r.nx ((see (em v p.1).1, p.1.2), p.2)) ∈ E} := by
      refine (measurable_fst.fst.prodMk (r.mnx.comp ((((meas_see.comp (meas_em v).fst).comp measurable_fst).prodMk measurable_fst.snd).prodMk measurable_snd))) hE
    rw [Lam_succ H j mT hT h0 hE, ← H.both j ih mT hT mE]
    have n0 : ∀ᵐ c ∂wlk Φ (w v) (φ v), c ∉ Ps Φ G w φ r v y j (lvS r v \ T) :=
      measure_eq_zero_iff_ae_notMem.1 ((ih _ (meas_lvS.diff mT)).trans h0)
    refine measure_congr ?_
    filter_upwards [H.env, H.nice, n0] with c hE1 hN h1
    refine propext ⟨?_, ?_⟩
    · rintro ⟨hd, m', ⟨-, h2⟩, h3, h4⟩
      obtain ⟨m, σ, a1, a2, a3, a4, a5, a6⟩ := (hN hd).bwd h2 h3
      have hm : (Φ.front c, m) ∈ T := by
        by_contra h5
        exact h1 ⟨hd, m, ⟨hE1 hd, a1⟩, a3, a2, h5⟩
      refine ⟨hd, m, σ, hm, a5 _ (H.live (hT _ hm).2.1), a4, ?_⟩
      show (_, _) ∈ E
      exact a6 ▸ h4
    · rintro ⟨hd, m, σ, h2, h3, h4, h5⟩
      obtain ⟨b1, b2⟩ := (hN hd).fwd H.site (hT _ h2).1.2 (hT _ h2).2.2.2.1 (H.live (hT _ h2).2.1) h3 h4
      exact ⟨hd, _, ⟨hE1 hd, b2⟩, b1, h5⟩

end IGBlueprint.Lib.N11_4Shb
