import IGBlueprint.Lib.N34_5FinAsmX
import IGBlueprint.Lib.N29_16FinOpp

/-!
# Node 34.5, assembly: one target on the space of fields

`canon`: the clauses of the frozen statement for one target and all marks, for the canonical sample.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} {e : PlaneField → Inward} {g : ℕ → PlaneField → ℤ} {m : ℤ}

theorem dual_gt (hk : flowing k) : 4 < dual k := by
  unfold dual
  rw [lt_div_iff₀ hk.1]; linarith [hk.2]

theorem oi_good (hk : flowing k) : (ordinaryInversion k).good :=
  ⟨by show 0 < dual k; linarith [dual_gt hk], by show -2 < dual k - 6; linarith [dual_gt hk]⟩

theorem oi_P (hk : flowing k) : (ordinaryInversion k).P = period k := by
  show period (dual (dual k)) = period k
  congr 1
  unfold dual
  have := hk.1.ne'
  field_simp

/-- The law of the ray has all properties of a generated ray. -/
theorem ray_ae (hk : flowing k) {X : PlaneField → PlaneRay} {G : PlaneField → PlanePair (ordinaryInversion k)}
    (hG : ∀ h, (G h).1 = X h) (hX : HasLawOn (plaw (sd k)) G (entrance (ordinaryInversion k))) :
    ∀ᵐ h ∂plaw (sd k), (X h).generated ∧ Continuous (X h).X ∧ X h ∈ N24_5.Good := by
  have h2 := (N24_5.planeLaw_rayLaw (oi_good hk)).2.1
  rw [← N24_5.Closed.map_fst_entrance (oi_good hk), ← hX.2] at h2
  have h3 := ae_of_ae_map hX.1 (ae_of_ae_map measurable_fst.aemeasurable h2)
  filter_upwards [h3] with h h4
  rw [hG] at h4
  refine ⟨h4.1, h4.2.1, ?_, ?_, h4.2.1⟩
  · exact continuous_iff_continuousAt.2 fun t => ((h4.1 (t + 1)).2.1).continuousAt (Iic_mem_nhds (by linarith))
  · exact continuous_iff_continuousAt.2 fun t => ((h4.1 (t + 1)).2.2.1).continuousAt (Iic_mem_nhds (by linarith))

/-- The contour is read from the field seen from the target. -/
theorem ctr_read (hk : flowing k) (u : ℂ) :
    Recovers (plaw (sd k)) (fun h => reduceField (ordinaryInversion k).r (moveField ⊤ u 0 h)) (ctr k) := by
  obtain ⟨h1, h2, h3⟩ := Ok.period_eq hk
  have hr : 0 < (ordinaryInversion k).r := h1 ▸ h2
  have key : ∀ r : ℝ, 0 < r → r = period k → Recovers (plaw (sd k)) (nf r u 0) (ctr k) := by
    rintro _ hr rfl
    refine ⟨(measurable_nf _ _ _).aemeasurable, fun y => planeContour k (nf (period k) (-u) 0 y.rep),
      (N32_2Fin.n32_2 k hk).1.1.comp ((measurable_nf _ _ _).comp (N21_2.measurable_rep hr)), ae_of_all _ fun h => ?_⟩
    show planeContour k (nf (period k) (-u) 0 (reduceField (period k) (moveField ⊤ u 0 h)).rep) =
      planeContour k (reduceField (period k) h)
    congr 1
    rw [N21_2.rep_reduce hr, N21_2.canon]
    unfold nf
    rw [N30_4FinCod.moveField_shift, reduce_shift_int]
    congr 1
    refine N25_2.fld_ext fun φ => ?_
    rw [N28_2Fin.moveField_apply (maps_top (-u)), N28_2Fin.moveField_apply (maps_top u)]
    simp only [zero_mul, add_zero]
    congr 1
    refine DFunLike.ext _ _ fun z => ?_
    simp only [N28_2Fin.bk_apply]
    congr 1
    ring
  exact key _ hr h1

/-- **One target, on the space of fields.** -/
theorem canon (h34 : Open34_2) (s2 : SameStep) (s4 : TipStep) (F : Facts k u q L R e g m) :
    ∃ X : PlaneField → PlaneRay,
      HasLawOn (plaw (sd k)) (fun h => (X h, invertedField (ordinaryInversion k)
        (reduceField (ordinaryInversion k).r (moveField ⊤ u 0 h)))) (entrance (ordinaryInversion k)) ∧
      Recovers (plaw (sd k)) (fun h => reduceField (ordinaryInversion k).r (moveField ⊤ u 0 h)) X ∧
      Recovers (plaw (sd k)) (ctr k) X ∧
      (∀ᵐ h ∂plaw (sd k), (ctr k h).atMark u ∧ (e h).fromContour u (ctr k h) ∧ (e h).projects (X h) ∧
        (8 ≤ dual k → StrictMonoOn (e h).A (e h).I)) ∧
      ∀ j, atEarlierVisit (plaw (sd k)) k (q j) u id (L j) (R j) e := by
  have hk := F.setup.flow
  have hP := isProb_plaw (good hk)
  obtain ⟨h1, h2, h3⟩ := Ok.period_eq hk
  obtain ⟨hr, X, hX, hXi⟩ := h34 (plaw (sd k)) (oi_good hk) (dual_gt hk) (by rw [oi_P hk, h1]; linarith)
    (srv k u q L R e g m) F.valid F.tests
  have hXa := ray_ae hk (X := X) (fun _ => rfl) hX
  have hpr : ∀ᵐ h ∂plaw (sd k), Ok k u q L R e h ∧ (e h).projects (X h) ∧ X h ∈ N24_5.Good := by
    filter_upwards [F.ok, hXi, hXa] with h o h4 h5
    exact ⟨o, s4 _ _ o.fine.contour.2.2 h5.1 h5.2.1 h4, h5.2.2⟩
  have hc : Recovers (plaw (sd k)) (ctr k) X := by
    let ev : Contour → ℚ → ℂ := fun c t => c.η t
    have hev : Measurable ev := measurable_pi_iff.2 fun t =>
      (measurable_pi_apply (t : ℝ)).comp (measurable_fst.comp (comap_measurable fun c : Contour => (c.η, _)))
    have hcm := N32_3Fin.measurable_ctr hk
    refine Recovers.trans (rec_map hcm.aemeasurable hev) ?_
    have hinj : ∀ h, (Ok k u q L R e h ∧ (e h).projects (X h) ∧ X h ∈ N24_5.Good) → ∀ h',
        (Ok k u q L R e h' ∧ (e h').projects (X h') ∧ X h' ∈ N24_5.Good) → (ev ∘ ctr k) h = (ev ∘ ctr k) h' → X h = X h' := by
      intro h h6 h' h7 he
      obtain ⟨_, _, _, G, _, _⟩ := h6.1.geo.world
      obtain ⟨_, _, _, G', _, _⟩ := h7.1.geo.world
      have e1 : ctr k h = ctr k h' := by
        have : (ctr k h).η = (ctr k h').η := Continuous.ext_on Rat.denseRange_cast G.thru.cont G'.thru.cont (by
          rintro _ ⟨t, rfl⟩
          exact congrFun he t)
        calc ctr k h = ⟨(ctr k h).η⟩ := rfl
          _ = ⟨(ctr k h').η⟩ := by rw [this]
          _ = _ := rfl
      obtain ⟨a1, a2⟩ := same_all s2 h6.1 h7.1 e1
      have hI : (e h').I = (e h).I := by rw [h6.1.I_eq, h7.1.I_eq, e1]
      refine ray_eq h6.1.fine.contour.2.2.1 (fun s => (a1 s).2) hI (fun t ht => ?_) a2 h6.2.1 h7.2.1
      rw [h6.1.fine.contour.2.1 t ht, h7.1.fine.contour.2.1 t (hI ▸ ht), e1]
    obtain ⟨G, hG, hGe⟩ := N26_1Fin.inj_factor (N32_3Fin.std_plaw k) (hev.comp hcm).aemeasurable
      (measurable_fst.comp_aemeasurable hX.1) N28_3.measurable_encodeRay N28_3.measurable_decodeRay
      (hpr.mono fun h h6 => N28_3.decode_encodeRay h6.2.2) (E := {h | Ok k u q L R e h ∧ (e h).projects (X h) ∧ X h ∈ N24_5.Good})
      hpr hinj
    exact ⟨(hev.comp hcm).aemeasurable, G, hG, hGe.mono fun _ h => h.symm⟩
  refine ⟨X, hX, Recovers.trans (ctr_read hk u) hc, hc, ?_, fun j => ⟨?_, fun h => g j h + m, F.lvl j, ?_⟩⟩
  · filter_upwards [hpr] with h h4
    obtain ⟨j, hj⟩ := h4.1.sites.mem
    refine ⟨?_, h4.1.fine.contour, h4.2.1, h4.1.fine.strict⟩
    rw [← hj]
    ext t
    exact h4.1.hit j
  · exact (F.ok_at j).mono fun h o => o.1.fine.ident j o.2
  · have hrj := hr j
    rw [F.law_eq j] at hrj
    have hq : 0 < (ordinaryInversion k).q := (oi_good hk).1
    set K : CircleWord → Measure DiskPair := diskK (ordinaryInversion k).q 0 ((ordinaryInversion k).C + (ordinaryInversion k).P)
      with hK
    have hKp : ProbKernelOn (Rcp (ordinaryInversion k).ρ) K := kern_diskK _ _ _ _ hq
    have hw' : Measurable fun y : Curve × (Walls × (Window × (Sph → Sph) × ℝ) × ℝ × (ℝ → Window) × (ℝ → CircleWord)) × Patch ×
        CircleWord => y.2.2.2 := measurable_snd.comp (measurable_snd.comp measurable_snd)
    have hZs : ∀ᵐ h ∂lawAt k u q j, Zc k u q L R e g m j h = (srv k u q L R e g m).Z j h := (F.Z_ae j).mono fun _ h => h.symm
    show Given (lawAt k u q j) (fun h => (pst k q j h, (wal L R j h, (len k u q L R j h).chartCode,
      (e h).levels (ordinaryInversion k) (lev k q e j h) (g j h + m)), off k u q L R j h, wrd k q e g m j h))
      (fun h => ((e h).future (lev k q e j h) (g j h + m), (e h).diskField (ordinaryInversion k) (lev k q e j h) (fld k u L j h)))
      fun y => K y.2.2.2
    refine given_word (F := (srv k u q L R e g m).Z j)
      (G := fun h => ((srv k u q L R e g m).tail j h, (srv k u q L R e g m).chart j h)) (w := fun y => y.2.2)
      (meas_rcp _) hKp hw' hrj ?_ ?_ ?_ ?_
    · refine rec_congr (F := Zc k u q L R e g m j) ?_ hZs (ae_of_all _ fun _ => rfl)
      have h4 := F.read_pof j
      have h5 := Recovers.trans h4 (F.read_pst j)
      exact Recovers.pair h5 (Recovers.pair (Recovers.trans h5 (F.lvl j)) (Recovers.pair
        (Recovers.trans h4 (rec_map (F.pof_meas j) measurable_snd)) (Recovers.trans h5 (F.read_wrd j))))
    · filter_upwards [F.ok_at j] with h o
      show ((sph (ctr k h) (e h)).future ((srv k u q L R e g m).s j h) (g j h + m),
        (sph (ctr k h) (e h)).diskField _ ((srv k u q L R e g m).s j h) ((srv k u q L R e g m).field j h)) = _
      rw [o.1.level o.2, o.1.field_eq j]; rfl
    · filter_upwards [hZs] with h h4
      rw [← h4]; rfl
    · filter_upwards [F.ok_at j] with h o
      exact o.1.wrd_mem o.2

end IGBlueprint.Lib.N34_5Fin
