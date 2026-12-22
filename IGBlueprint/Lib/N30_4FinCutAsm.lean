import IGBlueprint.Lib.N30_4FinCurDefs
import IGBlueprint.Lib.N30_4FinCutRd
import IGBlueprint.Lib.N30_4FinCutRep

/-!
# Node 30.4: the own cuts before a time are read from the own past and the field near the other pieces

`cutRead`: the proof of `CutRead`. All rays are turned by the integer of the own ray at the time `S`. The turned rays of the
other labels, stopped inside `O`, are functions of the turned field on `O` (`read_other`); the turned own ray up to `q` is
part of the observation. Then the schedule is replayed (`replayC`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4FinCut
open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin

variable {n l : ℕ} {Ω : Type} {L : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {p : Seed} {U O : Window} {z : Fin n → ℂ} {γ : Ω → Fin n → Ray} {s : Ω → Schedule n l}
  {W : Fin n → ℕ → Window} {N : Ω → ℤ} {i₀ : Fin n} {q : ℝ}

/-- **The replay, up to null sets**, on an event `E` which is known. -/
theorem known_okC (hrg : ∀ᵐ x ∂P, ∀ i, Rg p (around U (z i)) (γ x i)) (hN : U ≠ ⊤ → ∀ x, N x = 0)
    {E : Set Ω} (hE : MeasurableSet[Com L P] E)
    (hW : ∀ i ≠ i₀, z i ∈ points O → Wins O (z i) (W i))
    (hin : ∀ i ≠ i₀, z i ∈ points O → ∀ k, insideCompactly (W i k) (around U (z i)))
    (hm : ∀ i ≠ i₀, z i ∈ points O → ∀ k, Measurable[Com L P] fun x =>
      (Ray.stop (around U (z i)) (W i k) (γ x i)).addIndex (N x))
    {Y : Ω → Ray} (hY : Measurable[Com L P] Y) (hown : ∀ x ∈ E, ∀ m, Y x m = ((γ x i₀ m).addIndex (N x)).absolute q)
    (ha : Schedule.adapted U z P γ s .all) :
    Known P L {x | x ∈ E ∧ ∀ j, okC U O z i₀ q (γ x) (s x j)} := by
  obtain ⟨-, ha⟩ := ha
  have hval := fun j => (ha j).1
  have hlab := fun j => (ha j).2.1.2
  have htim := fun j => (ha j).2.2.2
  choose f hf hfx using hlab
  choose C hC hCx using fun j (a : ℚ) => htim j a
  choose B' hB' hBC using hC
  let g : Ω → Fin n → Ray := fun x i => Ray.addIndex (γ x i) (N x)
  have hrep : ∀ x (M : RequestList n), Request.report U z (g x) M .all =
      Request.report U z (γ x) M .all := fun x M => report_shift U z (γ x) (fun h => hN h x) M
  let S : Set Ω := {x | (∀ i, Rg p (around U (z i)) (γ x i)) ∧
    (∀ j, (s x j).atCut.valid (around U (z (s x j).label)) (γ x (s x j).label)) ∧
    (∀ j, f j (Request.report U z (γ x) ((List.ofFn (s x)).take j) .all) =
      ((s x j).label, decide ((s x j).atCut = .seed))) ∧
    ∀ j (a : ℚ), (s x j).atCut.byTime (around U (z (s x j).label)) (γ x (s x j).label) a ↔
      Request.report U z (γ x) ((List.ofFn (s x)).take j ++ [⟨(s x j).label, .cut a, true⟩]) .all
        ∈ B' j a}
  have hS : ∀ᵐ x ∂P, x ∈ S := by
    filter_upwards [hrg, ae_all_iff.2 hval, ae_all_iff.2 hfx,
      ae_all_iff.2 fun j => ae_all_iff.2 fun a => hCx j a] with x h1 h2 h3 h4
    refine ⟨h1, h2, fun j => ?_, fun j a => ?_⟩
    · refine (h3 j).trans ?_
      simp
    · refine (h4 j a).trans ?_
      rw [← hBC j a]; rfl
  let T : Set Ω := S ∩ E
  let mT : MeasurableSpace T := MeasurableSpace.comap Subtype.val (Com L P)
  have hv : ∀ (V : Window) (a : Ray) (M : ℤ) (c : RayCut), c.valid V a → c.valid V (Ray.addIndex a M) :=
    fun V a M c h => by cases c <;> exact h
  have hb : ∀ (V : Window) (a : Ray) (M : ℤ) (t : ℝ) (c : RayCut),
      c.byTime V (Ray.addIndex a M) t ↔ c.byTime V a t := fun V a M t c => by cases c <;> exact Iff.rfl
  have R : RulesC p U O z (fun x : T => g x) (fun x : T => s x) W i₀ q :=
    { rg := fun x i => (x.2.1.1 i).addIndex _
      own := fun m => by
        have h1 : (fun x : T => (g x i₀ m).absolute q) = fun x : T => Y x m := funext fun x => (hown x x.2.2 m).symm
        rw [h1]
        exact (measurable_pi_apply m).comp (Measurable.comp hY (comap_measurable _))
      wins := hW
      inside := hin
      meas := fun i hii hi k => measurable_stop_subtype (hm i hii hi k)
      valid := fun x j => hv _ _ _ _ (x.2.1.2.1 j)
      label := fun j => ⟨f j, hf j, fun x => by rw [hrep]; exact x.2.1.2.2.1 j⟩
      time := fun j a => ⟨B' j a, hB' j a, fun x => by
        rw [hrep]; exact (hb _ _ _ _ _).trans (x.2.1.2.2.2 j a)⟩ }
  obtain ⟨A, hA, hAx⟩ := (replayC R l le_rfl).1
  refine known_congr ?_ (@MeasurableSet.inter Ω (Com L P) _ _ hE hA)
  filter_upwards [hS] with x hx
  refine and_congr_right fun hxE => ?_
  have h3 : x ∈ A ↔ (⟨x, hx, hxE⟩ : T) ∈ innC U O z (fun x : T => g x) (fun x : T => s x) i₀ q l :=
    iff_of_eq (congrArg (fun D : Set T => (⟨x, hx, hxE⟩ : T) ∈ D) hAx)
  rw [h3]
  have h4 : ∀ j, okC U O z i₀ q (g x) (s x j) ↔ okC U O z i₀ q (γ x) (s x j) := fun j => by
    unfold okC
    rw [show (s x j).seen U z (g x) = _ from N25_1Fin.seen_shift U z (γ x) (s x j)]
  exact ⟨fun h j _ => (h4 j).2 (h j), fun h j => (h4 j).1 (h j j.2)⟩

end IGBlueprint.Lib.N30_4FinCut

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin N30_4FinCut

variable {n : ℕ}

/-- **The own cuts before a time are read from the own past and the field near the other pieces.** -/
theorem cutRead (d : Survey n) (m : ℕ) : CutRead d m := by
  intro ho Ω _ P r hs ha i s₀ k O hO q S N
  obtain ⟨hp, hq4, -, hfam⟩ := hs
  have hk : flowing d.p.q := ⟨hp.1, hq4⟩
  have hrg := ae_rg N27_3K8.h21 N27_3K8.h22 hp hfam
  have hfit := hfam.1
  have hray := hfam.2.2.2.1
  obtain ⟨κ, hk', hpk⟩ : ∃ κ, flowing κ ∧ d.p = N28_4Fin.sd κ := ⟨_, hk, ho⟩
  rw [hpk] at hfit hray
  let F : Ω → Reports n × Fld O := fun x =>
    (Request.report d.b.U d.z (r.γ x) [⟨i, .cut (S x), true⟩, ⟨i, .cut (max q (S x)), true⟩] .all,
      restrictField O (shift (r.h x) (-(N x : ℝ) * d.p.r)))
  have hF : Measurable[observed F] F := comap_measurable F
  have hN : d.b.U ≠ ⊤ → ∀ x, -N x = 0 := fun hU x => by
    have : N x = 0 := ite_eq_right hU
    rw [this, neg_zero]
  -- the two entries of the report
  have hor : ∀ x, Request.origin d.b.U d.z (r.γ x)
      [⟨i, .cut (S x), true⟩, ⟨i, .cut (max q (S x)), true⟩] = N x := fun x => by
    show _ = Request.origin _ _ _ _
    unfold Request.origin
    simp
  have hin1 : Inhabited (Fin n × RayCut × Bool × Ray) := ⟨(i, default)⟩
  have h0 : ∀ x, N30_2Rec.entry (F x).1 0 = (i, .cut (S x), true, Ray.addIndex ((RayCut.cut (S x)).sample (r.γ x i)) (-N x)) :=
    fun x => by
      show N30_2Rec.entry (Request.report _ _ _ _ _) 0 = _
      unfold Request.report
      rw [hor]
      simp [N30_2Rec.entry, Request.shows]
  have h1 : ∀ x, N30_2Rec.entry (F x).1 1 =
      (i, .cut (max q (S x)), true, Ray.addIndex ((RayCut.cut (max q (S x))).sample (r.γ x i)) (-N x)) :=
    fun x => by
      show N30_2Rec.entry (Request.report _ _ _ _ _) 1 = _
      unfold Request.report
      rw [hor]
      simp [N30_2Rec.entry, Request.shows]
  have hSm : Measurable[observed F] S := by
    have h2 := (N30_2Meas.measurable_tcv.comp (measurable_fst.comp (measurable_snd.comp
      ((N30_2Rec.measurable_entry 0).comp measurable_fst)))).comp hF
    convert h2 using 1
    funext x
    show S x = N30_2Meas.tcv (N30_2Rec.entry (F x).1 0).2.1
    rw [h0]; rfl
  let Y : Ω → Ray := fun x => (N30_2Rec.entry (F x).1 1).2.2.2
  have hY : Measurable[observed F] Y := (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    ((N30_2Rec.measurable_entry 1).comp measurable_fst)))).comp hF
  have hE : MeasurableSet[Com (observed F) P] {x | S x < q} := le_com _ (hSm measurableSet_Iio)
  -- windows for the other labels
  have hex : ∀ j, ∃ W : ℕ → Window, d.z j ∈ points O → Wins O (d.z j) W := fun j => by
    by_cases hj : d.z j ∈ points O
    · obtain ⟨W, hW⟩ := exists_wins hj; exact ⟨W, fun _ => hW⟩
    · exact ⟨fun _ => ⊤, fun h => absurd h hj⟩
  choose W hW using hex
  have key := known_okC (L := observed F) (N := fun x => -N x) (O := O) (W := W) (i₀ := i) (q := q) hrg hN hE
    (fun j _ => hW j)
    (fun j _ hj k => ⟨(hW j hj).cpt k, fun w hw => N25_1Fin.mem_around.2 (hO ((hW j hj).sub k w hw))⟩)
    (fun j _ hj k => by
      obtain ⟨T, hT, hTe⟩ := read_other hk' hfit (hray j) hO ((hW j hj).zero k) ((hW j hj).conn k) ((hW j hj).cpt k)
        ((hW j hj).sub k)
      refine measurable_com_congr (g := fun x => T (F x).2) ?_
        ((hT.comp (measurable_snd.comp hF)).mono le_com le_rfl)
      filter_upwards [hTe] with x hx
      rw [← hx (-N x), Int.cast_neg, ← hpk])
    (hY.mono le_com le_rfl)
    (fun x hx m => by
      show (N30_2Rec.entry (F x).1 1).2.2.2 m = _
      rw [h1, max_eq_left (le_of_lt hx)]; rfl)
    ha
  convert key using 1
  ext x
  exact ⟨fun ⟨h2, h3, h4⟩ => ⟨h2, fun j => ⟨h3 j, h4 j⟩⟩, fun ⟨h2, h3⟩ => ⟨h2, fun j => (h3 j).1, fun j => (h3 j).2⟩⟩

end IGBlueprint.Lib.N30_4Fin

