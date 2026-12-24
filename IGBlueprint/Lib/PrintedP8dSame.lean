import IGBlueprint.Lib.PrintedP8dInteger
import IGBlueprint.Lib.N25_2Plane

/-!
# The two contact rules for the conic lines: two lines from one point off the singularity

The lines of the angles `v` and `v'` from `exp u` have, on their two sides, the contact rule.  Each
line has the heights of the seed flows of the discs up to one integer; the two integers give the
integer of the statement.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.P8d

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.PrintedP8d

/-- The law of the field of an admissible background is a probability measure. -/
theorem background_prob {b : Background} (hb : b.valid) : IsProbabilityMeasure b.law := by
  obtain ⟨U, m, g⟩ := b
  rcases hb with ⟨hG, hne, hm, -⟩ | ⟨hU, -, hg⟩
  · have e : (Background.mk U m g).law = gffLaw U m := if_neg hne
    rw [e]
    exact IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw hG.2
      (ContinuousOn.locallyIntegrableOn
        (fun z hz => (hm z hz).1.continuousAt.continuousWithinAt) U.isOpen.measurableSet)
  · change U = ⊤ at hU
    change g.plane at hg
    subst hU
    have e : (Background.mk ⊤ m g).law = g.planeLaw ⊤ := if_pos rfl
    rw [e]
    have hr := IGBlueprint.Lib.N25_2.period_pos hg
    obtain ⟨ν, hν⟩ := IGBlueprint.Lib.N21_2.exists_isWPField hr
    have hw : IsWPField (wpField (IGBlueprint.Lib.N25_2.period g)) := Classical.epsilon_spec ⟨ν, hν⟩
    haveI := hw.1
    have e0 : g.planeLaw ⊤ = (wpField (IGBlueprint.Lib.N25_2.period g)).map fun x => g.localize ⊤ x.rep := by
      cases g <;> rfl
    rw [e0]
    have hV : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
    have hloc : Measurable fun x : WPField (IGBlueprint.Lib.N25_2.period g) => g.localize ⊤ x.rep :=
      (IGBlueprint.Lib.N25_2Pin.measurable_pin hV hg).comp
        ((IGBlueprint.Lib.N2_3R.measurable_restrictField le_top).comp
          (IGBlueprint.Lib.N21_2.measurable_rep hr))
    exact (Measure.isProbabilityMeasure_map_iff hloc.aemeasurable).2 inferInstance

/-- **R8.** Two lines of different angles from one point off the singularity. -/
theorem conic_same_start_rule (b : Background) (p : Seed) (u : ℂ) (v v' : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p) (h₀ : 0 ∈ points b.U)
    (hu : Complex.exp u ∈ points b.U) :
    ∀ᵐ h ∂b.law, ∃ j : ℤ, ∀ m : ℤ,
      let F := offGraph b p u v h
      let G := offGraph b p u v' h
      let A : Passage := { F.passage with offset := -v - m * (p.r - period p.q) + j * period p.q }
      let B : Passage := { G.passage with offset := -v' }
      ∀ s t, A.freshAt B s t → deck m (F.u s) = G.u t →
        (A.sameIn B s t → A.matchedIn B p.q s t ∧ A.matchedOut B p.q s t) ∧
        (¬ A.sameIn B s t → A.rule B p.q s t) := by
  classical
  have := background_prob hb.1
  have hf := flowing_of hp hk
  have hσ : (sd p.q).σ ≠ 0 := σ_ne (good hf) hk
  have hχ : chi p.q ≠ 0 := hσ
  have hid : HasLawOn b.law (fun h : Fld b.U => h) b.law := ⟨aemeasurable_id', Measure.map_id'⟩
  obtain ⟨V, z, Λ, J1, -, hback1, H1⟩ :=
    exists_diskSeeds b p hp hk hb (v / (sd p.q).σ) b.law (fun h => h) hid
  have := H1.prob
  obtain ⟨V', z', Λ', J2, hJ2, hback2, H2⟩ :=
    exists_diskSeeds b p hp hk hb (v' / (sd p.q).σ) J1 (fun e => e.1) H1.law
  have := H2.prob
  have H1' := H1.comp (J' := J2) measurable_fst hJ2
  have key : ∀ᵐ w ∂J2, ∃ j : ℤ, ∀ m : ℤ,
      let F := offGraph b p u v w.1.1
      let G := offGraph b p u v' w.1.1
      let A : Passage := { F.passage with offset := -v - m * (p.r - period p.q) + j * period p.q }
      let B : Passage := { G.passage with offset := -v' }
      ∀ s t, A.freshAt B s t → deck m (F.u s) = G.u t → Meet p.q A B s t := by
    filter_upwards [off_integer u v hp hk hb h₀ hu H1', off_integer u v' hp hk hb h₀ hu H2,
      diskSeeds_rule hp hk hb H1' H2, diskSeeds_isPath hp hk H1', diskSeeds_isPath hp hk H2]
      with w hF hG hR hP hP'
    obtain ⟨jF, hFp, hFn⟩ := hF
    obtain ⟨jG, hGp, hGn⟩ := hG
    refine ⟨jF - jG, fun m => ?_⟩
    intro F G A B s t hfr hdeck
    have hs0 : s ∈ Ioi (0 : ℝ) := hfr.1.2.1.1
    have ht0 : t ∈ Ioi (0 : ℝ) := hfr.2.1.2.1.1
    obtain ⟨L, hL, hxL, hlog, i, s', hS, hN⟩ := hFn s hs0
    obtain ⟨L', hL', hxL', hlog', j, t', hS', hN'⟩ := hGn t ht0
    have hx : Complex.exp (G.u t) = Complex.exp (F.u s) := by
      have e : (fullTurn : ℂ) * (m : ℂ) * Complex.I = (m : ℂ) * (2 * π * Complex.I) := by
        unfold fullTurn; push_cast; ring
      rw [← hdeck]
      simp only [deck]
      rw [Complex.exp_add, e, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have p1 := hS.germ.pos
    have p2 := hS'.germ.pos
    have p1' := p1.trans (show F.pos s = Complex.exp (F.u s) from rfl)
    have p2' := p2.trans (show G.pos t = Complex.exp (F.u s) from hx)
    change Complex.exp (F.u s) ∈ points L.win at hxL
    change L.sh.log (Complex.exp (F.u s)) = F.u s at hlog
    change Complex.exp (G.u t) ∈ points L'.win at hxL'
    change L'.sh.log (Complex.exp (G.u t)) = G.u t at hlog'
    rw [hx] at hxL' hlog'
    have M := hR L L' hL hL' i j m s' t' ⟨hS.fresh, hS'.fresh, p1'.trans p2'.symm⟩
      (p1' ▸ hxL) (p1' ▸ hxL') (by rw [p1', hlog, hlog', ← hdeck])
    have pc := hP L hL i 0
    have pd := hP' L' hL' j 0
    set e : ℝ := -(m * (p.r - period p.q)) with he
    have M1 := Arg.meet_near hχ (b := Arg.raised { F.passage with offset := -v + jF * period p.q } e)
      (a := Arg.raised (seedLine p.q (v / (sd p.q).σ) (z L i) (w.1.2 L) i 0) e)
      (c := seedLine p.q (v' / (sd p.q).σ) (z' L' j) (w.2 L') j 0)
      (d := { G.passage with offset := -v' + jG * period p.q })
      ⟨pc.ord, pc.arc⟩ ⟨hFp.ord, hFp.arc⟩ pd hGp (u := s') (s := s) (v := t') (t := t)
      hS.time hs0 hS'.time ht0 (Arg.near_raised hN e) hN' (by
        have e1 : Arg.raised (seedLine p.q (v / (sd p.q).σ) (z L i) (w.1.2 L) i 0) e
            = { seedLine p.q (v / (sd p.q).σ) (z L i) (w.1.2 L) i 0 with
                offset := (seedLine p.q (v / (sd p.q).σ) (z L i) (w.1.2 L) i 0).offset
                  - m * (p.r - period p.q) } := by
          simp only [Arg.raised, he, sub_eq_add_neg]
        rw [e1]; exact M)
    have M2 := Arg.meet_raised M1 (-(jG * period p.q))
    have eA : Arg.raised (Arg.raised { F.passage with offset := -v + jF * period p.q } e)
        (-(jG * period p.q)) = A := by
      show ({ F.passage with offset := -v + jF * period p.q + e + -(jG * period p.q) } : Passage)
        = { F.passage with offset := -v - m * (p.r - period p.q) + ((jF - jG : ℤ) : ℝ) * period p.q }
      rw [he]; push_cast; ring_nf
    have eB : Arg.raised { G.passage with offset := -v' + jG * period p.q } (-(jG * period p.q))
        = B := by
      show ({ G.passage with offset := -v' + jG * period p.q + -(jG * period p.q) } : Passage)
        = { G.passage with offset := -v' }
      rw [add_neg_cancel_right]
    rw [eA, eB] at M2
    exact M2
  have k1 : ∀ᵐ x ∂J1, ∃ j : ℤ, ∀ m : ℤ,
      let F := offGraph b p u v x.1
      let G := offGraph b p u v' x.1
      let A : Passage := { F.passage with offset := -v - m * (p.r - period p.q) + j * period p.q }
      let B : Passage := { G.passage with offset := -v' }
      ∀ s t, A.freshAt B s t → deck m (F.u s) = G.u t → Meet p.q A B s t := by
    refine (hback2 (fun w => ∃ j : ℤ, ∀ m : ℤ,
      let F := offGraph b p u v w.1.1
      let G := offGraph b p u v' w.1.1
      let A : Passage := { F.passage with offset := -v - m * (p.r - period p.q) + j * period p.q }
      let B : Passage := { G.passage with offset := -v' }
      ∀ s t, A.freshAt B s t → deck m (F.u s) = G.u t → Meet p.q A B s t) key).mono
      fun x hx => ?_
    obtain ⟨_, h⟩ := hx
    exact h
  refine (hback1 (fun w => ∃ j : ℤ, ∀ m : ℤ,
    let F := offGraph b p u v w.1
    let G := offGraph b p u v' w.1
    let A : Passage := { F.passage with offset := -v - m * (p.r - period p.q) + j * period p.q }
    let B : Passage := { G.passage with offset := -v' }
    ∀ s t, A.freshAt B s t → deck m (F.u s) = G.u t → Meet p.q A B s t) k1).mono fun x hx => ?_
  obtain ⟨_, h⟩ := hx
  exact h

end IGBlueprint.PrintedIV.P8d
