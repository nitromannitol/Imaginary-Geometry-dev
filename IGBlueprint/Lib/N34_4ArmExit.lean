import IGBlueprint.Lib.N34_4OneLift
import IGBlueprint.Lib.N34_4EveryMeeting
import IGBlueprint.Lib.N34_4LineStays
import IGBlueprint.Lib.N34_4LineExit
import IGBlueprint.Lib.N34_4PinchEnd
import IGBlueprint.Lib.N34_4PinchWalls
import IGBlueprint.Lib.N34_4RoomCorners
import IGBlueprint.Lib.N34_4RoomConvexOf
import IGBlueprint.Lib.N34_4BandAssembly
import IGBlueprint.Lib.N34_4TwoSeed
import IGBlueprint.Lib.N34_4RoomGap
import IGBlueprint.Lib.N34_4NoCross
import IGBlueprint.Lib.N32_3FinCl
import IGBlueprint.Lib.N29_12Fin
import IGBlueprint.Lib.N28_4FinContact
import IGBlueprint.Lib.N28_4FinNode
import IGBlueprint.Lib.N28_4NoSplit

/-! Node 34.4, piece D1: a flow line from a seed of a room of the right side runs in the room up to
its exit corner, where it joins the flow line from the centre, and never comes back. The statement
about the corners is made on the log lift of the line, not in the plane. IG.tex, lem:cellblock. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

open private moved tame_moved rules_moved tame_log tame_log_project tame_lift log_addIndex from
  IGBlueprint.Lib.N34_4OneLift

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N28_4 IGBlueprint.Lib.N24_5Ray IGBlueprint.Lib.N29_11
  IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N28_4Fin (sd plaw Mat)
open IGBlueprint.Lib.N28_2Fin (Co Fol)
open IGBlueprint.Lib.N32_1Fin (pth rays)
open IGBlueprint.Lib.N32_3Fin (seeds Smp)

variable {Ω : Type} [MeasurableSpace Ω]

/-- **A continuous log lift of the ray from `w` obeys the rule with both walls of a room of the
right side** at any one of its times. -/
theorem lift_rules (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk0 : flowing k) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (w : ℂ) (Y : Ω → Ray) (hLθ : ordinarySample P (.plane (period k)) k w (π/2) h Y) :
    ∀ᵐ x ∂P, ∀ α : ℝ → ℂ, Continuous α →
      (∀ t, Complex.exp (α t) + z = (Passage.ray ⊤ w (Y x) k (π/2)).pos t) → ∀ τ : ℝ,
        ∃ A : Passage, A.pos = α ∧ Tame A ∧
          Tame (incidentPair k (wallData L R x) .right).1 ∧
          Tame (incidentPair k (wallData L R x) .right).2 ∧
          (∃ j : ℤ, A.offset =
            (incidentPair k (wallData L R x) .right).2.offset + j * period k) ∧
          (∀ v, (incidentPair k (wallData L R x) .right).1.pos v = α τ →
            RuleClauses k (incidentPair k (wallData L R x) .right).1 A v τ) ∧
          (∀ v, (incidentPair k (wallData L R x) .right).2.pos v = α τ →
            RuleClauses k (incidentPair k (wallData L R x) .right).2 A v τ) := by
  obtain ⟨hfit, hh, hY⟩ := hLθ
  obtain ⟨_, _, hL⟩ := hl
  obtain ⟨_, _, hR⟩ := hr
  filter_upwards [every_meeting k (π/2) (-π/2) (π/2) hk0 (.plane (period k)) rfl P h hfit hh z w
      L R Y hL hR hY,
    ae_two_rays hk0 hfit rfl hp hh hL hR, ae_two_rays hk0 hfit rfl hp hh hY hY] with x hE hLR hYY
  intro α hαc hαe τ
  have hU : (Background.plane (period k)).U = ⊤ := rfl
  have ha : ∀ v : ℂ, around (⊤ : Window) v = ⊤ := fun v => by
    unfold around
    exact ite_eq_left rfl
  simp only [hU] at hE
  set p := Seed.flow k 0 0 with hpdef
  have hpr : p.r = period k := flow_r_period hk0.1
  have hpos : (Passage.ray ⊤ w (Y x) k (π/2)).pos τ = z + Complex.exp (α τ) := by
    rw [← hαe τ, add_comm]
  have hliveY : ∀ t, Ray.live (around ⊤ w) (Y x) t := fun t => by
    rw [ha]; exact hYY.1.1 t
  have hz : (Passage.fromRay ⊤ w (Y x) p (π/2) 0).pos τ ≠ z := by
    intro h0
    change (Passage.ray ⊤ w (Y x) k (π/2)).pos τ = z at h0
    rw [hpos] at h0
    exact Complex.exp_ne_zero _ (add_eq_left.1 h0)
  have hw' : (Passage.fromRay ⊤ w (Y x) p (π/2) 0).pos τ ≠ w :=
    N27_3.ray_ne_seed ⊤ w (Y x) k (π/2) τ
  obtain ⟨mm, hm1, hm2⟩ := hE τ (hliveY τ) hz hw'
  set W := Passage.fromRay ⊤ w (Y x) p (π/2) mm with hW
  have hW0 : Tame (Passage.fromRay ⊤ w (Y x) p (π/2) 0) := tame_of_lines hYY.1 w k (π/2)
  have hWt : Tame W := tame_gauge _ _ _ _ _ mm 0 hW0
  have hWpos : ∀ t, W.pos t = (Passage.ray ⊤ w (Y x) k (π/2)).pos t := fun t =>
    (fromRay_twin ⊤ w (Y x) p (π/2) mm 0 t).pos.self_of_nhds
  set c : ℤ := (L x).groundIndex with hc
  set A : Passage := ⟨univ, α, fun a b => W.arg a b - expTurn (α a) (α b),
    W.offset + c * period k⟩ with hA
  have hAt : Tame A := tame_lift hWt hαc (fun t => by rw [hWpos]; exact hαe t) _
  have hAp : A.project z = moved W (c * period k) := by
    have h1 : (A.project z).I = (moved W (c * period k)).I := hWt.all.symm
    have h2 : (A.project z).pos = (moved W (c * period k)).pos := by
      funext t
      change Complex.exp (α t) + z = W.pos t
      rw [hWpos]; exact hαe t
    have h3 : (A.project z).arg = (moved W (c * period k)).arg := by
      funext a b
      change W.arg a b - expTurn (α a) (α b) + expTurn (α a) (α b) = W.arg a b
      rw [sub_add_cancel]
    have ext : ∀ a b : Passage, a.I = b.I → a.pos = b.pos → a.arg = b.arg →
        a.offset = b.offset → a = b := by
      rintro ⟨⟩ ⟨⟩ h1 h2 h3 h4
      cases h1; cases h2; cases h3; cases h4; rfl
    exact ext _ _ h1 h2 h3 rfl
  have key : ∀ (X : Ray) (θ' : ℝ) (j : ℤ), Lines X →
      (∀ t, Ray.live (around ⊤ z) X t →
        (Passage.fromRay ⊤ z X p θ' 0).pos t = (Passage.fromRay ⊤ w (Y x) p (π/2) 0).pos τ →
        ∀ n : ℤ, RuleClauses k (Passage.fromRay ⊤ z X p θ' n) W t τ) →
      Tame (Passage.logLine ⊤ (X.addIndex c) p θ' j) ∧
        ∀ v, (Passage.logLine ⊤ (X.addIndex c) p θ' j).pos v = α τ →
          RuleClauses k (Passage.logLine ⊤ (X.addIndex c) p θ' j) A v τ := by
    intro X θ' j hX hrule
    have hb : Tame (Passage.logLine ⊤ (X.addIndex c) p θ' j) := tame_log (hX.addIndex c) p θ' j
    refine ⟨hb, fun v hv => ?_⟩
    have hbp : Tame ((Passage.logLine ⊤ (X.addIndex c) p θ' j).project z) :=
      tame_log_project (hX.addIndex c) p θ' j z
    have hFp : Passage.fromRay ⊤ z X p θ' (j + c) =
        (Passage.logLine ⊤ X p θ' (j + c)).project z := by
      unfold Passage.fromRay
      rw [ha]
    have hbF : (Passage.logLine ⊤ (X.addIndex c) p θ' j).project z =
        moved (Passage.fromRay ⊤ z X p θ' (j + c)) (c * period k) := by
      rw [log_addIndex hX, hFp, hpr]
      rfl
    have hF : Tame (Passage.fromRay ⊤ z X p θ' (j + c)) := hFp ▸ tame_log_project hX p θ' (j + c) z
    have hAq : Tame (A.project z) := hAp ▸ tame_moved hWt _
    have hmeet : (Passage.fromRay ⊤ z X p θ' 0).pos v =
        (Passage.fromRay ⊤ w (Y x) p (π/2) 0).pos τ := by
      have h1 : (Passage.fromRay ⊤ z X p θ' (j + c)).pos v = Complex.exp (α τ) + z := by
        have h2 := congrArg (fun a : Passage => a.pos v) hbF
        change Complex.exp ((Passage.logLine ⊤ (X.addIndex c) p θ' j).pos v) + z =
          (Passage.fromRay ⊤ z X p θ' (j + c)).pos v at h2
        rw [← h2, hv]
      have ht : (Passage.fromRay ⊤ z X p θ' 0).pos v =
          (Passage.fromRay ⊤ z X p θ' (j + c)).pos v :=
        ((fromRay_twin ⊤ z X p θ' (j + c) 0 v).pos.self_of_nhds).symm
      rw [ht, h1, add_comm]
      exact hpos.symm
    have hrr := hrule v (by rw [ha]; exact hX.1 v) hmeet (j + c)
    have hrr' : RuleClauses k ((Passage.logLine ⊤ (X.addIndex c) p θ' j).project z)
        (A.project z) v τ := by
      rw [hbF, hAp]
      exact rules_moved hF hWt hrr
    exact meet_of_project z hb hAt hbp hAq hv hrr'
  have kA := key (L x) (π/2) 0 hLR.1 hm1
  have kB := key (R x) (-π/2) 0 hLR.2.1 hm2
  have hpair : (incidentPair k (wallData L R x) .right) =
      (Passage.logLine ⊤ ((R x).addIndex c) p (-π/2) 0,
        Passage.logLine ⊤ ((L x).addIndex c) p (π/2) 0) := by
    unfold incidentPair wallData Ray.ground Ray.companion sheets
    rfl
  rw [hpair]
  refine ⟨A, rfl, hAt, kB.1, kA.1, ⟨0 - mm + c, ?_⟩, kB.2, kA.2⟩
  change -(π/2) * p.σ - mm * p.r + c * period k =
    -(π/2) * p.σ - (0 : ℤ) * p.r + ((0 - mm + c : ℤ) : ℝ) * period k
  rw [hpr]
  push_cast; ring

/-- A point of the upper wall of a cell is not over a point of the cell. -/
theorem wall_not_over {a b : Passage} (ha : a.line) (hb : b.line) (hab : Above a.pos b.pos)
    (hba : Above b.pos (N29_5.deckLine a 1)) {d : ℂ} (hd : d ∈ a.gapRegion b) (t : ℝ) :
    Complex.exp (b.pos t) ≠ Complex.exp d := by
  intro he
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have hPa := N29_5.properLine_of_line ha
  have hPb := N29_5.properLine_of_line hb
  have hD1 := N29_5.proper_deckLine ha 1
  have hbu : b.pos t ∉ upSet b.pos ∧ b.pos t ∉ downSet b.pos := by
    obtain ⟨-, -, -, hcov, -⟩ := hPb.sides
    have h1 : b.pos t ∉ upSet b.pos ∪ downSet b.pos := by
      rw [hcov]
      exact fun h => h (mem_range_self t)
    exact ⟨fun h => h1 (Or.inl h), fun h => h1 (Or.inr h)⟩
  have hn' : b.pos t = d + ((2 * Real.pi * n : ℝ) : ℂ) * Complex.I := by
    rw [hn]; push_cast; ring
  have hpair : N29_5.DeckPair a { a with pos := N29_5.deckLine a 1 } :=
    ⟨ha, rfl, N29_1.Above.trans hPa hPb hab hba⟩
  have hd0 : d ∈ N29_5.deckGap a 0 := by
    refine ⟨?_, ?_⟩
    · rw [N29_5.deckLine_zero]; exact hd.1
    · rw [zero_add]
      exact Above.down_subset hPb hD1 hba hd.2
  have hs := N29_5.deckGap_shift (k := n) hd0
  rw [← hn', zero_add] at hs
  rcases lt_trichotomy n 0 with h | h | h
  · have h1 := (N29_5.above_deck_le hpair (show n + 1 ≤ 0 by omega)).2 hs.2
    rw [N29_5.deckLine_zero] at h1
    exact hbu.2 (Above.down_subset hPa hPb hab h1)
  · apply hbu.2
    rw [hn', h]
    have hdb : d ∈ downSet b.pos := hd.2
    simpa using hdb
  · have h1 := (N29_5.above_deck_le hpair (show 1 ≤ n by omega)).1 hs.1
    exact hbu.1 (Above.up_subset hPb hD1 hba h1)

/-- **D1, the arm from a seed up to the exit corner of its room.** -/
theorem arm_exit_room {k : ℝ} (h2 : 2 < k) (h4 : k < 4) {z : ℂ} {L R : PlaneField → Ray}
    (hl : Smp k z (π/2) L) (hr : Smp k z (-π/2) R)
    (hrooms : ∀ᵐ x ∂plaw (sd k), ∀ e,
      BandRooms k z (wallData L R x) (ordinaryContour k x) e)
    {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F) (w : ℂ)
    (hnull : NullMeasurableSet {x : PlaneField |
      w ∈ points ((ordinaryContour k x).openSide z .right)} (plaw (sd k))) :
    ∀ᵐ x ∂(plaw (sd k)).restrict
        {x : PlaneField | w ∈ points ((ordinaryContour k x).openSide z .right)},
      ∃ (own : ℝ → ℂ) (r₀ : ℝ), ∀ u ∈ seeds z,
        u ∈ points ((diskAt k (wallData L R x) .right (w - z)).window z) →
        ∃ s : ℝ,
          (pt (pth (rays F (π/2) x) u s) =
              translate z (expPacked (diskAt k (wallData L R x) .right (w - z)).exit) ∧
            Mat (pth (rays F (π/2) x) u) own s r₀ ∧
            (∀ r < s, pth (rays F (π/2) x) u r ∈
              closure (points ((diskAt k (wallData L R x) .right (w - z)).window z))) ∧
            ∀ r ≥ s, pth (rays F (π/2) x) u r ∉
              points ((diskAt k (wallData L R x) .right (w - z)).window z)) ∧
          ∃ (β : ℝ → ℂ) (b : ℂ), ContinuousOn β (Iic s) ∧ Tendsto β atBot (𝓝 b) ∧
            b ∈ points (diskAt k (wallData L R x) .right (w - z)).dom ∧
            Complex.exp b + z = u ∧
            (∀ r ≤ s, Complex.exp (β r) + z = pth (rays F (π/2) x) u r ∧
              β r ∈ closure (points (diskAt k (wallData L R x) .right (w - z)).dom)) ∧
            (∀ r ≤ s, packed (β r) ≠ (diskAt k (wallData L R x) .right (w - z)).entry) ∧
            (∀ r < s, packed (β r) ≠ (diskAt k (wallData L R x) .right (w - z)).exit) ∧
            packed (β s) = (diskAt k (wallData L R x) .right (w - z)).exit := by
  have hk0 : 0 < k := by linarith
  have hk : flowing k := ⟨hk0, h4⟩
  have hP : IsProbabilityMeasure (plaw (sd k)) := N28_4Fin.isProb_plaw (N28_4Fin.good hk)
  have h28_3 : type_of% @IGBlueprint.n28_3 :=
    N28_4Fin.n28_3_of N29_12Fin.frozen27_5 N28_2Proof.n28_2
  -- a sample of the upper ray at every seed
  have hex : ∀ u : ℂ, ∃ S : PlaneField → Ray, Smp k u (π/2) S := fun u => by
    obtain ⟨S, -, hS, -⟩ := N28_4Fin.exists_sample (N28_4Fin.good hk) hF u (π/2)
    have : ordinarySample (plaw (sd k)) (.plane (sd k).r) k u (π/2) id S :=
      ⟨N28_4Fin.fits_plane hk, N32_3Fin.id_law k, hS⟩
    rw [N29_11Fin.sd_r hk] at this
    exact ⟨S, this⟩
  choose Lu hLu using hex
  have hcell := cellLines k (plaw (sd k)) z id L R h28_3 hk0 h4 hP hl hr
  have hver : ∀ᵐ x ∂plaw (sd k), ∀ u ∈ seeds z,
      ∃ j : ℤ, Lu u x = ((N28_4Fin.ray F (π/2) u x).addIndex j).sequence :=
    (ae_ball_iff (N32_3Fin.seeds_countable z)).2 fun u _ =>
      N28_4Fin.sample_ray hk hF (N32_3Fin.id_law k) ((hLu u).ray hk)
  have hrules : ∀ᵐ x ∂plaw (sd k), ∀ u ∈ seeds z, u ≠ z →
      MeetRuleAt k (Passage.ray ⊤ z (R x) k (-π/2)) (Passage.ray ⊤ u (Lu u x) k (π/2)) ∧
      MeetRuleAt k (Passage.ray ⊤ z (L x) k (π/2)) (Passage.ray ⊤ u (Lu u x) k (π/2)) ∧
      ∀ α : ℝ → ℂ, Continuous α →
        (∀ t, Complex.exp (α t) + z = (Passage.ray ⊤ u (Lu u x) k (π/2)).pos t) → ∀ τ : ℝ,
          ∃ A : Passage, A.pos = α ∧ Tame A ∧
            Tame (incidentPair k (wallData L R x) .right).1 ∧
            Tame (incidentPair k (wallData L R x) .right).2 ∧
            (∃ j : ℤ, A.offset =
              (incidentPair k (wallData L R x) .right).2.offset + j * period k) ∧
            (∀ v, (incidentPair k (wallData L R x) .right).1.pos v = α τ →
              RuleClauses k (incidentPair k (wallData L R x) .right).1 A v τ) ∧
            (∀ v, (incidentPair k (wallData L R x) .right).2.pos v = α τ →
              RuleClauses k (incidentPair k (wallData L R x) .right).2 A v τ) := by
    refine (ae_ball_iff (N32_3Fin.seeds_countable z)).2 fun u _ => ?_
    by_cases hu : u = z
    · exact Eventually.of_forall fun x h => absurd hu h
    have hzu : z ≠ u := Ne.symm hu
    filter_upwards [two_seed_rule N29_12Fin.frozen27_5 N28_2Proof.n28_2 hk (-π/2) (π/2)
        (.plane (period k)) (plaw (sd k)) id hl.1 rfl hP hl.2.1 z u R (Lu u) hzu hr.2.2
        (hLu u).2.2,
      two_seed_rule N29_12Fin.frozen27_5 N28_2Proof.n28_2 hk (π/2) (π/2)
        (.plane (period k)) (plaw (sd k)) id hl.1 rfl hP hl.2.1 z u L (Lu u) hzu hl.2.2
        (hLu u).2.2,
      lift_rules k (plaw (sd k)) z id L R hk hP hl hr u (Lu u) (hLu u)] with x h1 h2 h3 _
    exact ⟨h1.2.2, h2.2.2, h3⟩
  filter_upwards [ae_restrict_of_ae (N32_3Fin.good_ae hk hF hl hr), ae_restrict_of_ae hcell,
    ae_restrict_of_ae hrooms, ae_restrict_of_ae hver, ae_restrict_of_ae hrules,
    ae_restrict_mem₀ hnull] with x g hcl hrm hv hru hwV
  set m := diskAt k (wallData L R x) .right (w - z) with hm
  set b := incidentPair k (wallData L R x) .right with hb
  -- the room of `w`
  have hwin : ∀ l : Lens, IsOpen ((fun y => y + z) '' l.physical) →
      points (l.window z) = (fun y => y + z) '' (Complex.exp '' points l.dom) :=
    fun l h => h.interior_eq
  have hopen : ∀ l : Lens, IsOpen ((fun y => y + z) '' l.physical) := by
    intro l
    refine (Homeomorph.addRight z).isOpenMap _ ?_
    unfold Lens.physical
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨d, hd, rfl⟩
    have h3 := (Complex.hasStrictDerivAt_exp d).map_nhds_eq (Complex.exp_ne_zero d)
    rw [← h3]
    exact image_mem_map (l.dom.2.mem_nhds hd)
  have hspec : ∃ l : Lens, l.atWalls k (wallData L R x) .right ∧ l.scaled ∧
      w - z ∈ l.physical := by
    obtain ⟨l, hl1, hl2, hl3⟩ := (hrm .right).2.1
      (connectedComponentIn (points ((ordinaryContour k x).openSide z .right)) w) ⟨w, hwV, rfl⟩
    refine ⟨l, hl1, hl2, ?_⟩
    have h7 : w ∈ points (l.window z) := by
      rw [hl3]; exact mem_connectedComponentIn hwV
    rw [hwin l (hopen l)] at h7
    obtain ⟨v, hv1, hvw⟩ := h7
    have : v = w - z := by rw [← hvw]; ring
    rw [← this]; exact hv1
  have hmw : m.atWalls k (wallData L R x) .right := (Classical.epsilon_spec hspec).1
  have hcpt : IsCompact (closure (points m.dom)) := ((hrm .right).2.2 m hmw).1
  -- the walls
  have hcl' : b.1.line ∧ b.2.line ∧ Above b.1.pos b.2.pos ∧
      Above b.2.pos (N29_5.deckLine b.1 1) := hcl .right
  have hP1 : ProperLine b.1.pos := N29_5.properLine_of_line hcl'.1
  have hP2 : ProperLine b.2.pos := N29_5.properLine_of_line hcl'.2.1
  obtain ⟨hgapo, -⟩ := gap_facts k (wallData L R x) .right (hcl .right)
  have hgap : b.1.gapRegion b.2 = upSet b.1.pos ∩ downSet b.2.pos := rfl
  have hinc : m.incident b.1 b.2 := hmw.1
  obtain ⟨-, ⟨u0, -, hdom⟩, -⟩ := id hinc
  have hDsub : points m.dom ⊆ b.1.gapRegion b.2 := by
    rw [hdom]
    exact connectedComponentIn_subset _ _
  obtain ⟨c0, c1, s0, s1, t0, t1, hen, hex', hRC⟩ :=
    room_corners m b.1 b.2 hcl'.1 hcl'.2.1 hinc hcpt
  have hc01 : c0 ≠ c1 := by
    rw [← hRC.a0, ← hRC.a1]
    exact fun h => hRC.s_lt.ne (hP1.inj h)
  have hpinj : ∀ a c : ℂ, packed a = packed c → a = c := fun a c h => by
    rw [← N29_5.unpack_packed a, ← N29_5.unpack_packed c, h]
  -- the walls over the plane
  have hne : (-π/2 : ℝ) ≠ π/2 := by
    intro h0
    linarith [Real.pi_pos]
  have hw1 : ∀ t, Complex.exp (b.1.pos t) + z = (Passage.ray ⊤ z (R x) k (-π/2)).pos t := by
    intro t
    have h1 := own_exp (z := z) (L := L) (R := R) (k := k) (x := x) (e := .right)
      (θ := -π/2) (Or.inr rfl) t
    have h3 : ownPassage k (wallData L R x) .right (-π/2) = b.1 := by
      unfold ownPassage
      dsimp only
      rw [ite_eq_right hne]
      rfl
    rw [h3, ite_eq_right hne] at h1
    exact h1
  have hw2 : ∀ t, Complex.exp (b.2.pos t) + z = (Passage.ray ⊤ z (L x) k (π/2)).pos t := by
    intro t
    have h1 := own_exp (z := z) (L := L) (R := R) (k := k) (x := x) (e := .right)
      (θ := π/2) (Or.inl rfl) t
    have h3 : ownPassage k (wallData L R x) .right (π/2) = b.2 := by
      unfold ownPassage
      dsimp only
      rw [ite_eq_left rfl]
      rfl
    rw [h3, ite_eq_left rfl] at h1
    exact h1
  have hzs : z ∈ seeds z := mem_insert _ _
  set own := pth (rays F (π/2) x) z with hown
  have hownray : ∀ t, (Passage.ray ⊤ z (L x) k (π/2)).pos t = own t := by
    intro t
    obtain ⟨j, hj⟩ := g.left
    rw [hj]
    exact (g.world.nL z hzs).pos_eq t
  refine ⟨own, t1, fun u hu huW => ?_⟩
  -- the seed and the lift of its arm
  have huW' := huW
  rw [hwin m (hopen m)] at huW'
  obtain ⟨_, ⟨b0, hb0, rfl⟩, hb0u⟩ := huW'
  replace hb0u : Complex.exp b0 + z = u := hb0u
  have huz : u ≠ z := by
    intro h
    rw [h] at hb0u
    exact Complex.exp_ne_zero b0 (add_eq_right.1 hb0u)
  set xu := pth (rays F (π/2) x) u with hxu
  have hRid : N28_4Fin.Ridge xu u := (g.world.nL u hu).ridge u
  have hRown : N28_4Fin.Ridge own z := (g.world.nL z hzs).ridge z
  have hxz : ∀ t, xu t - z ≠ 0 := fun t =>
    sub_ne_zero.2 (g.world.neL u hu z hzs huz t)
  have hlim : Tendsto (fun t => xu t - z) atBot (𝓝 (Complex.exp b0)) := by
    have h1 := hRid.bot.sub_const z
    rwa [show u - z = Complex.exp b0 by rw [← hb0u]; ring] at h1
  obtain ⟨β, hβc, hβe, hβlim⟩ := exists_log_lim (g := fun t => xu t - z)
    (hRid.cont.sub continuous_const) hxz hlim
  have hβx : ∀ t, Complex.exp (β t) + z = xu t := fun t => by
    rw [hβe]; ring
  have hray : ∀ t, Complex.exp (β t) + z = (Passage.ray ⊤ u (Lu u x) k (π/2)).pos t := by
    intro t
    rw [hβx]
    obtain ⟨j, hj⟩ := hv u hu
    rw [hj]
    exact ((g.world.nL u hu).pos_eq t).symm
  obtain ⟨hrule1, hrule2, hA⟩ := hru u hu huz
  set bw := Passage.ray ⊤ u (Lu u x) k (π/2) with hbw
  have hbpos : bw.pos = fun v => Complex.exp (β v) + z := funext fun v => (hray v).symm
  have hb0gap : b0 ∈ upSet b.1.pos ∩ downSet b.2.pos := hgap ▸ hDsub hb0
  have hβD : ∀ᶠ v in atBot, β v ∈ points m.dom := hβlim.eventually_mem (m.dom.2.mem_nhds hb0)
  have hβ0 : ∀ᶠ v in atBot, β v ∈ upSet b.1.pos ∩ downSet b.2.pos :=
    hβD.mono fun v h => hgap ▸ hDsub h
  have hC1 : ∀ v, β v ∈ closure (upSet b.1.pos) :=
    line_stays hP1 hβc (Passage.ray ⊤ z (R x) k (-π/2)) bw z (funext fun t => (hw1 t).symm)
      hbpos hk hrule1
      (offset_sub_ray (⊤ : Window) z u (R x) (Lu u x) k (-π/2) (π/2) (Or.inr rfl) (Or.inl rfl))
      (Or.inl ⟨rfl, rfl⟩) (hβ0.mono fun v h => h.1)
  have hC2 : ∀ v, β v ∈ closure (downSet b.2.pos) :=
    line_stays hP2 hβc (Passage.ray ⊤ z (L x) k (π/2)) bw z (funext fun t => (hw2 t).symm)
      hbpos hk hrule2
      (offset_sub_ray (⊤ : Window) z u (L x) (Lu u x) k (π/2) (π/2) (Or.inl rfl) (Or.inl rfl))
      (Or.inr ⟨rfl, rfl⟩) (hβ0.mono fun v h => h.2)
  -- the line leaves the room, so it comes to both walls
  obtain ⟨T0, hT0⟩ := eventually_atBot.1 hβD
  have hfar : ∀ᶠ t in atTop, β t ∉ closure (points m.dom) := by
    have hK : IsCompact ((fun v => Complex.exp v + z) '' closure (points m.dom)) :=
      hcpt.image (Complex.continuous_exp.add continuous_const)
    have h1 := hRid.top.eventually (Bornology.isBounded_def.1 hK.isBounded)
    exact h1.mono fun t ht h => ht ⟨β t, h, hβx t⟩
  obtain ⟨T1, hT1, hT01⟩ := (hfar.and (eventually_ge_atTop T0)).exists
  set S : Set ℝ := {r | β r ∈ range b.1.pos ∧ β r ∈ range b.2.pos} with hS
  have hmiss1 : ∀ q ∈ points m.dom, q ∉ range b.1.pos := by
    intro q hq h
    obtain ⟨-, -, -, hcov, -⟩ := hP1.sides
    have h1 : q ∈ upSet b.1.pos ∪ downSet b.1.pos := Or.inl (hgap ▸ hDsub hq).1
    rw [hcov] at h1
    exact h1 h
  have hSbdd : ∀ r ∈ S, T0 < r := by
    intro r hr
    exact lt_of_not_ge fun h => hmiss1 _ (hT0 r h) hr.1
  have hpp := path_pinch hP1 hP2 (u0 := u0) (ℓ := fun r => β (T0 + r)) (t := T1 - T0)
    (sub_nonneg.2 hT01) (hβc.comp (continuous_const.add continuous_id)).continuousOn
    (by
      change β (T0 + 0) ∈ connectedComponentIn (upSet b.1.pos ∩ downSet b.2.pos) u0
      rw [add_zero, ← hgap, ← hdom]
      exact hT0 T0 le_rfl)
    (fun r _ => ⟨hC1 _, hC2 _⟩)
    (by
      change β (T0 + (T1 - T0)) ∉ closure (connectedComponentIn
        (upSet b.1.pos ∩ downSet b.2.pos) u0)
      rw [add_sub_cancel, ← hgap, ← hdom]
      exact hT1)
  obtain ⟨σ, hσ, -, hσD, hσ1, hσ2, -⟩ := hpp
  have hSne : S.Nonempty := ⟨T0 + σ, hσ1, hσ2⟩
  have hScl : IsClosed S :=
    ((isClosed_range_line hP1).preimage hβc).inter ((isClosed_range_line hP2).preimage hβc)
  have hSb : BddBelow S := ⟨T0, fun r hr => (hSbdd r hr).le⟩
  set s := sInf S with hs
  have hsS : s ∈ S := hScl.csInf_mem hSne hSb
  have hβcl : ∀ r ≤ s, β r ∈ closure (points m.dom) := by
    intro r hr
    rcases le_or_gt r T0 with h | h
    · exact subset_closure (hT0 r h)
    have h1 : s ≤ T0 + σ := csInf_le hSb ⟨hσ1, hσ2⟩
    have h3 := hσD (r - T0) ⟨by linarith, by linarith [hr.trans h1]⟩
    change β (T0 + (r - T0)) ∈ closure (connectedComponentIn
      (upSet b.1.pos ∩ downSet b.2.pos) u0) at h3
    rwa [add_sub_cancel, ← hgap, ← hdom] at h3
  -- the first point of both walls is the exit corner
  have hend : packed (β s) = m.entry ∨ packed (β s) = m.exit :=
    pinch_is_end m b.1 b.2 hcl'.1 hcl'.2.1 hinc hcl'.2.2.1 _ (hβcl s le_rfl) hsS.1 hsS.2
  obtain ⟨A, hAp, hAt, hb1, hb2, hAo, hR1, hR2⟩ := hA β hβc hray s
  obtain ⟨v1, hv1⟩ := hsS.1
  obtain ⟨v2, hv2⟩ := hsS.2
  have hpw := pinch_walls k h2 h4 m A b.1 b.2 hAt hb1 hb2 hcl'.1 hcl'.2.1 hmw.1 hmw.2
    (wall_offsets k hk0 _ .right) s v1 v2 (by rw [hAp]; exact hv1.symm)
    (by rw [hAp]; exact hv2.symm)
    ⟨1, one_pos, fun t ht => by rw [hAp]; exact hβcl t ht.2⟩
    (by rw [hAp]; exact hend) (Or.inr hAo) (hR1 v1 hv1) (hR2 v2 hv2)
  have hexit : packed (β s) = m.exit := by rw [← hAp]; exact hpw.1
  have hsc1 : β s = c1 := hpinj _ _ (hexit.trans hex')
  have hv2r : v2 = t1 := hP2.inj (by rw [hv2, hsc1, hRC.b1])
  -- after the corner the line runs along the wall of its own angle
  obtain ⟨u1, -, v3, -, hsu, hvv, hpiece⟩ := hpw.2.2 hAo
  obtain ⟨-, ψ, hψm, hψc, hψs, -, hψe⟩ := match_of_piece hAt hb2 hsu hvv hpiece
  have hfol : Co xu own s t1 := by
    refine ⟨u1, hsu, ψ, hψs.trans hv2r, hψc, hψm, fun r hr => ?_⟩
    have h1 : b.2.pos (ψ r) = β r := by
      have := hψe hr
      rwa [hAp] at this
    rw [← hownray, ← hw2, h1, hβx]
  have hmat : Mat xu own s t1 :=
    N28_4Fin.mat_of_rule hRid hRown (g.world.cL u hu z hzs) hfol
  have hboth : ∀ (r : ℝ) (c : ℂ), β r = c → b.1.pos s0 = c ∧ b.2.pos t0 = c ∨
      b.1.pos s1 = c ∧ b.2.pos t1 = c → r ∈ S := by
    rintro r c rfl (⟨h1, h3⟩ | ⟨h1, h3⟩)
    · exact ⟨⟨s0, h1⟩, ⟨t0, h3⟩⟩
    · exact ⟨⟨s1, h1⟩, ⟨t1, h3⟩⟩
  refine ⟨s, ⟨?_, hmat, ?_, ?_⟩, β, b0, hβc.continuousOn, hβlim, hb0, hb0u,
    fun r hr => ⟨hβx r, hβcl r hr⟩, ?_, ?_, hexit⟩
  · rw [hex', translate_expPacked_packed, ← hsc1, hβx]
  · intro r hr
    rw [hwin m (hopen m), image_image, ← hβx r]
    exact image_closure_subset_closure_image
      (Complex.continuous_exp.add continuous_const) ⟨β r, hβcl r hr.le, rfl⟩
  · intro r hr hrW
    obtain ⟨e, he⟩ := hmat
    rw [hwin m (hopen m), image_image] at hrW
    obtain ⟨d, hd, hdr⟩ := hrW
    have h1 : Complex.exp (b.2.pos (e ⟨r, hr⟩)) = Complex.exp d := by
      have h3 : own (e ⟨r, hr⟩) = xu r := he ⟨r, hr⟩
      rw [← hownray, ← hw2, ← hdr] at h3
      exact add_right_cancel h3
    exact wall_not_over hcl'.1 hcl'.2.1 hcl'.2.2.1 hcl'.2.2.2 (hDsub hd) _ h1
  · intro r hr h
    have h1 : β r = c0 := hpinj _ _ (h.trans hen)
    have h3 : r ∈ S := hboth r c0 h1 (Or.inl ⟨hRC.a0, hRC.b0⟩)
    have h5 : r = s := le_antisymm hr (csInf_le hSb h3)
    exact hc01 (by rw [← h1, h5, hsc1])
  · intro r hr h
    have h1 : β r = c1 := hpinj _ _ (h.trans hex')
    have h3 : r ∈ S := hboth r c1 h1 (Or.inr ⟨hRC.a1, hRC.b1⟩)
    exact (csInf_le hSb h3).not_gt hr

end IGBlueprint.Lib.N34_4
