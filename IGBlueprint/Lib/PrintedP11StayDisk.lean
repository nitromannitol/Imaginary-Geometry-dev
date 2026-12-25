import IGBlueprint.Lib.PrintedP11StayConic
import IGBlueprint.Lib.PrintedP8bRule

/-!
# Theorem 1.7, two travel-disc lines of a conic setting stay together

`merged_stay_conic_off_off_any`: two travel-disc lines of one conic setting do not separate after a
common piece; the two starts may be the same point.  The contact rule at every meeting of the two lines
(`conic_off_rule_every_any`) gives that a common past has a common future; `follow` carries the common
piece to every later time.  `merged_stay_conic_off_off` is the case of distinct starts.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin

/-- What is used of a maximal line. -/
private structure Long (V : Set ℂ) (a : Passage) : Prop where
  path : IsPath a
  dom : a.I = Ioi 0
  cont : Continuous a.pos
  clamp : ∀ m, a.pos (max m 0) = a.pos m
  range : ∀ m, a.pos m ∈ V
  nolim : ∀ z ∈ V, ¬Tendsto a.pos atTop (𝓝 z)

private def Rule (a b : Passage) : Prop :=
  ∀ s t : ℝ, 0 < s → 0 < t → a.pos s = b.pos t → Co (neg a.pos) (neg b.pos) (-s) (-t) →
    Co a.pos b.pos s t

private theorem reach {V : Set ℂ} {a b : Passage} (ha : Long V a) (hb : Long V b)
    (hR : Rule a b) (s t : ℝ) (h : a.sameOut b s t) :
    ∀ T ∈ a.I, ∃ u ∈ a.I, ∃ v ∈ b.I, T ≤ u ∧ s < u ∧ t < v ∧ a.piece s u = b.piece t v := by
  intro T _
  obtain ⟨u₀, hu₀, v₀, hv₀, hsu, htv, he⟩ := h
  have hu₀' : (0 : ℝ) < u₀ := by rw [ha.dom] at hu₀; exact hu₀
  have hv₀' : (0 : ℝ) < v₀ := by rw [hb.dom] at hv₀; exact hv₀
  set s' := max s 0 with hs'
  set w := max t 0 with hw
  have hsu' : s' < u₀ := max_lt hsu hu₀'
  have hwv : w < v₀ := max_lt htv hv₀'
  have hs'0 : 0 ≤ s' := le_max_right _ _
  have hw0 : 0 ≤ w := le_max_right _ _
  have he' : a.piece s' u₀ = b.piece w v₀ := by
    rw [← piece_clamp ha.clamp hsu hu₀' ha.cont.continuousOn,
      ← piece_clamp hb.clamp htv hv₀' hb.cont.continuousOn]
    exact he
  have moves : ∀ {c : Passage}, Long V c → ∀ x q q' : ℝ, 0 ≤ x → x ≤ q → q < q' →
      ∃ m ∈ Icc q q', c.pos m ≠ c.pos q := by
    intro c hc x q q' hx hxq hqq
    have hm0 : 0 < (q + q') / 2 := by linarith
    have hloc : LocArc c.pos ((q + q') / 2) :=
      locArc_of (hc.path.arc _ (by rw [hc.dom]; exact hm0))
    obtain ⟨d, hd, -, hi⟩ := hloc
    have he0 : 0 < min d ((q' - q) / 2) := lt_min hd (by linarith)
    have hne : c.pos ((q + q') / 2) ≠ c.pos ((q + q') / 2 + min d ((q' - q) / 2)) := fun h1 => by
      have := hi (x₁ := (q + q') / 2) (x₂ := (q + q') / 2 + min d ((q' - q) / 2))
        ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith [min_le_left d ((q' - q) / 2)]⟩ h1
      linarith
    by_cases h1 : c.pos ((q + q') / 2) = c.pos q
    · exact ⟨(q + q') / 2 + min d ((q' - q) / 2),
        ⟨by linarith, by linarith [min_le_right d ((q' - q) / 2)]⟩,
        fun h2 => hne (h1.trans h2.symm)⟩
    · exact ⟨(q + q') / 2, ⟨by linarith, by linarith⟩, h1⟩
  obtain ⟨ς, hς0, -, hfol⟩ : ∃ ς, ς s' = w ∧ ς u₀ = v₀ ∧ Fol a.pos b.pos s' u₀ ς :=
    fol_of_moves hsu' hwv ha.cont.continuousOn hb.cont.continuousOn
      (fun q q' hq hqq _ => moves ha s' q q' hs'0 hq hqq)
      (fun q q' hq hqq _ => moves hb w q q' hw0 hq hqq) he'
  set c := (s' + u₀) / 2 with hc
  have hsc : s' < c := by rw [hc]; linarith
  have hcu : c < u₀ := by rw [hc]; linarith
  have hc0 : 0 < c := hs'0.trans_lt hsc
  have hςc : w < ς c := hς0 ▸ hfol.mono (left_mem_Icc.2 hsu'.le) ⟨hsc.le, hcu.le⟩ hsc
  have hςpos : 0 < ς c := hw0.trans_lt hςc
  have hco : Co a.pos b.pos c (ς c) := ⟨u₀, hcu, ς, rfl, hfol.mono' hsc.le le_rfl⟩
  set U := max T u₀ with hU
  have huU : u₀ ≤ U := le_max_right _ _
  have hcU : c < U := hcu.trans_le huU
  have hsU : s' < U := hsc.trans hcU
  obtain ⟨σ, hσ, hfσ⟩ : ∃ σ, σ c = ς c ∧ Fol a.pos b.pos c U σ :=
    follow (s := c) (t := ς c) (B := U) ha.cont.continuousOn hb.cont
      (fun q hq => locArc_of (hb.path.arc q (by rw [hb.dom]; exact hςpos.trans_le hq)))
      (fun r _ => hb.nolim _ (ha.range r))
      (fun q hq d hd heq hback => hR q d (hc0.trans hq.1) (hςpos.trans hd) heq hback) hco
  set τ : ℝ → ℝ := fun m => if m ≤ c then ς m else σ m with hτdef
  have e1 : EqOn τ ς (Icc s' c) := fun m hm => if_pos hm.2
  have e2 : EqOn τ σ (Icc c U) := fun m hm => by
    rcases eq_or_lt_of_le hm.1 with rfl | h1
    · show (if c ≤ c then ς c else σ c) = σ c
      rw [if_pos le_rfl, hσ]
    · exact if_neg (not_le.2 h1)
  have hun : Icc s' c ∪ Icc c U = Icc s' U := Icc_union_Icc_eq_Icc hsc.le hcU.le
  have f1 := hfol.mono' le_rfl hcu.le
  have hτ : Fol a.pos b.pos s' U τ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← hun]
      exact (f1.cont.congr e1).union_of_isClosed (hfσ.cont.congr e2) isClosed_Icc isClosed_Icc
    · rw [← hun]
      exact (f1.mono.congr e1.symm).union (hfσ.mono.congr e2.symm) (isGreatest_Icc hsc.le)
        (isLeast_Icc hcU.le)
    · intro m hm
      rcases le_total m c with h1 | h1
      · rw [e1 ⟨hm.1, h1⟩]; exact f1.pos m ⟨hm.1, h1⟩
      · rw [e2 ⟨h1, hm.2⟩]; exact hfσ.pos m ⟨h1, hm.2⟩
  have hτs : τ s' = w := by rw [e1 ⟨le_rfl, hsc.le⟩, hς0]
  have hτU : τ U = σ U := e2 ⟨hcU.le, le_rfl⟩
  have hwU : w < σ U := by
    rw [← hτs, ← hτU]
    exact hτ.mono (left_mem_Icc.2 hsU.le) (right_mem_Icc.2 hsU.le) hsU
  have h3 : a.piece s' U = b.piece w (σ U) := by
    have := arc_of_fol hsU ha.cont.continuousOn hb.cont.continuousOn hτ
    rw [hτs, hτU] at this
    exact this
  have hUpos : 0 < U := hu₀'.trans_le huU
  have hσpos : 0 < σ U := hw0.trans_lt hwU
  have htσ : t < σ U := lt_of_le_of_lt (le_max_left t 0) hwU
  refine ⟨U, by rw [ha.dom]; exact hUpos, σ U, by rw [hb.dom]; exact hσpos, le_max_left _ _,
    hsu.trans_le huU, htσ, ?_⟩
  rw [piece_clamp ha.clamp (hsu.trans_le huU) hUpos ha.cont.continuousOn,
    piece_clamp hb.clamp htσ hσpos hb.cont.continuousOn]
  exact h3

private theorem stay_of_rules {V : Set ℂ} {a b : Passage} (ha : Long V a) (hb : Long V b)
    (hab : Rule a b) (hba : Rule b a) : StayTogether a b := by
  intro s t h
  refine ⟨reach ha hb hab s t h, fun T hT => ?_⟩
  have h' : b.sameOut a t s := by
    obtain ⟨u, hu, v, hv, hsu, htv, he⟩ := h
    exact ⟨v, hv, u, hu, htv, hsu, he.symm⟩
  obtain ⟨v, hv, u, hu, h1, h2, h3, h4⟩ := reach hb ha hba t s h' T hT
  exact ⟨u, hu, v, hv, h1, h3, h2, h4.symm⟩

variable {Ω : Type} [MeasurableSpace Ω]

/-- Two travel-disc lines of a conic setting stay together. The two starts may be the same point. -/
theorem merged_stay_conic_off_off_any (b : Background) (p : Seed) (u₁ u₂ : ℂ) (v₁ v₂ : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p) (h₀ : 0 ∈ points b.U)
    (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld b.U) (hl : HasLawOn P h b.law) :
    ∀ᵐ x ∂P, StayTogether (offGraph b p u₁ v₁ (h x)).passage
      (offGraph b p u₂ v₂ (h x)).passage := by
  have hoff : ∀ (u : ℂ) (v : ℝ), Complex.exp u ∈ points b.U →
      ∀ᵐ x ∂P, (offGraph b p u v (h x)).continuation p u v (h x) := by
    intro u v hu
    have h1 := IGBlueprint.Lib.N29_12Fin.part_one frozen27_3 frozen27_5 IGBlueprint.n28_2
      hp hk hb v hu
    have h2 := h1.2
    rw [← hl.2] at h2
    filter_upwards [ae_of_ae_map hl.1 h2] with x hx
    exact hx.1
  have hrule : ∀ (w w' : ℂ) (v v' : ℝ), Complex.exp w ∈ points b.U → Complex.exp w' ∈ points b.U →
      ∀ᵐ x ∂P, ∀ s t : ℝ, 0 < s → 0 < t →
        (offGraph b p w v (h x)).pos s = (offGraph b p w' v' (h x)).pos t →
        (offGraph b p w v (h x)).passage.sameIn (offGraph b p w' v' (h x)).passage s t →
        (offGraph b p w v (h x)).passage.sameOut (offGraph b p w' v' (h x)).passage s t := by
    intro w w' v v' hw hw'
    have h1 := conic_off_rule_every_any b p w w' v v' hp hk hb h₀ hw hw'
    rw [← hl.2] at h1
    filter_upwards [ae_of_ae_map hl.1 h1] with x hx s t hs ht heq hin
    obtain ⟨j, hj⟩ := hx
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 heq.symm
    have hdk : deck n ((offGraph b p w v (h x)).u s) = (offGraph b p w' v' (h x)).u t := by
      rw [hn]; simp only [deck, fullTurn]; push_cast; ring
    obtain ⟨u, hu, v₃, hv₃, hsu, htv, hag⟩ := ((hj n s t hs ht hdk).1 hin).2
    exact ⟨u, hu, v₃, hv₃, hsu, htv, hag.1⟩
  filter_upwards [hoff u₁ v₁ hu₁, hoff u₂ v₂ hu₂, hrule u₁ u₂ v₁ v₂ hu₁ hu₂,
    hrule u₂ u₁ v₂ v₁ hu₂ hu₁] with x h1 h2 r12 r21
  set F := offGraph b p u₁ v₁ (h x) with hF
  set G := offGraph b p u₂ v₂ (h x) with hG
  have long : ∀ (H : OffRay) (u : ℂ), H.maximal b.U u → Long (points b.U \ {0}) H.passage := by
    intro H u hm
    obtain ⟨hcu, hconst, hrange, harc, hnl⟩ := hm
    refine ⟨⟨ordConnected_Ioi, fun q hq => harc q hq⟩, rfl,
      Complex.continuous_exp.comp hcu, fun m => ?_, fun m => hrange ⟨m, rfl⟩, hnl⟩
    show Complex.exp (H.u (max m 0)) = Complex.exp (H.u m)
    rcases le_total m 0 with h1 | h1
    · rw [max_eq_right h1, hconst 0 le_rfl, hconst m h1]
    · rw [max_eq_left h1]
  have lF := long F u₁ h1.1
  have lG := long G u₂ h2.1
  have rule : ∀ {a c : Passage} {V : Set ℂ}, Long V a → Long V c →
      (∀ s t : ℝ, 0 < s → 0 < t → a.pos s = c.pos t → a.sameIn c s t → a.sameOut c s t) →
      Rule a c := by
    intro a c V la lc hr s t hs ht heq hback
    have hsI : s ∈ a.I := by rw [la.dom]; exact hs
    have htI : t ∈ c.I := by rw [lc.dom]; exact ht
    exact (IGBlueprint.Lib.N28_2Fin.sameOut_iff la.path lc.path hsI htI).1
      (hr s t hs ht heq ((IGBlueprint.Lib.N28_2Fin.sameIn_iff la.path lc.path hsI htI).2 hback))
  exact stay_of_rules lF lG (rule lF lG r12) (rule lG lF r21)

/-- Two travel-disc lines of a conic setting from distinct starts stay together. -/
theorem merged_stay_conic_off_off (b : Background) (p : Seed) (u₁ u₂ : ℂ) (v₁ v₂ : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p) (h₀ : 0 ∈ points b.U)
    (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U)
    (_hne : Complex.exp u₁ ≠ Complex.exp u₂) (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld b.U) (hl : HasLawOn P h b.law) :
    ∀ᵐ x ∂P, StayTogether (offGraph b p u₁ v₁ (h x)).passage
      (offGraph b p u₂ v₂ (h x)).passage :=
  merged_stay_conic_off_off_any b p u₁ u₂ v₁ v₂ hp hk hb h₀ hu₁ hu₂ P h hl

end IGBlueprint.PrintedIV
