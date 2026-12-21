import IGBlueprint.S07
import IGBlueprint.S08
import IGBlueprint.Lib.N8_2Root
import IGBlueprint.Lib.N8_2Down
import IGBlueprint.Lib.N8_2Split
import IGBlueprint.Lib.N8_2Match

-- C1 audit for the proposed n8_2 body (no frozen edit). The open premises are explicit hypotheses.
open IGBlueprint MeasureTheory

/-- N73 is exactly the frozen n7_3, quantified. -/
example : Lib.N8_2Half.N73 := fun k s u hk hu => n7_3 k s u hk hu

/-- The proposed S08 body of n8_2, against the frozen statement (Wall.shieldLimit by defeq). -/
theorem n8_2_body_check
    (hmeas : ∀ k, ordinary k → Lib.N8_2Root.PassesMeasurable k)
    (hcore : ∀ k, ordinary k → Lib.N8_2Root.NearTop k)
    (k : ℝ) (hk : ordinary k) (M : Curve) (hm : Middle M)
    (u : Wall) (hu : u.valid) (h : u.top < 0) (b : ℕ → ℝ)
    (hc : ∀ n, 0 < b n ∧ ∀ i, u.pos i < b n) (hb : Filter.Tendsto b Filter.atTop Filter.atTop) :
    u.shieldLimit (fun n => u.changeTop (b n)) k .left M :=
  Lib.N8_2Root.n8_2_of_core (fun k s u hk hu => n7_3 k s u hk hu) k hk (hmeas k hk)
    (Lib.N8_2Root.topCore_of_near (fun k s u hk hu => n7_3 k s u hk hu) hk (hcore k hk))
    M hm u hu h b hc hb

/-- The same body with NearTop from the downward conditional laws and matched end data. -/
theorem n8_2_body_check_down
    (hmeas : ∀ k, ordinary k → Lib.N8_2Root.PassesMeasurable k)
    (hdown : ∀ k, ordinary k → ∀ u : Wall, u.valid → Lib.N8_2Down.DownGiven k u)
    (hrec : ∀ k, ordinary k → Lib.N8_2Down.RecordNear k)
    (k : ℝ) (hk : ordinary k) (M : Curve) (hm : Middle M)
    (u : Wall) (hu : u.valid) (h : u.top < 0) (b : ℕ → ℝ)
    (hc : ∀ n, 0 < b n ∧ ∀ i, u.pos i < b n) (hb : Filter.Tendsto b Filter.atTop Filter.atTop) :
    u.shieldLimit (fun n => u.changeTop (b n)) k .left M :=
  n8_2_body_check hmeas
    (fun k hk => Lib.N8_2Down.nearTop_of_records (hmeas k hk) (hdown k hk) (hrec k hk))
    k hk M hm u hu h b hc hb

/-- The same body with DownGiven from 7.3 and joint measurability of the downward reading. -/
theorem n8_2_body_check_meas
    (hmeas : ∀ k, ordinary k → Lib.N8_2Root.PassesMeasurable k)
    (hread : ∀ k, ordinary k →
      Measurable fun z : Lib.N8_2Down.UpData × HField => Lib.N8_2Down.downRead k z.1 z.2)
    (hrec : ∀ k, ordinary k → Lib.N8_2Down.RecordNear k)
    (k : ℝ) (hk : ordinary k) (M : Curve) (hm : Middle M)
    (u : Wall) (hu : u.valid) (h : u.top < 0) (b : ℕ → ℝ)
    (hc : ∀ n, 0 < b n ∧ ∀ i, u.pos i < b n) (hb : Filter.Tendsto b Filter.atTop Filter.atTop) :
    u.shieldLimit (fun n => u.changeTop (b n)) k .left M :=
  n8_2_body_check_down hmeas
    (fun k hk _ hu' => Lib.N8_2Down.downGiven_of_measurable (fun k s u hk hu => n7_3 k s u hk hu)
      hk hu' (hread k hk))
    hrec k hk M hm u hu h b hc hb

/-- The same body with an a.e. measurable reading `Φ` of the downward arc (N1's 7.3 interface:
`N7_3OnePass` replaces the retained chart by the measurable wall chart code on the good event),
and matched end data for its kernel `readKernel k Φ`. -/
theorem n8_2_body_check_reading
    (hmeas : ∀ k, ordinary k → Lib.N8_2Root.PassesMeasurable k)
    (hread : ∀ k, ordinary k → ∃ Φ : Lib.N8_2Down.UpData × HField → Curve, Measurable Φ ∧
      (∀ u : Wall, u.valid → ∀ᵐ h ∂(passWord k .left u).field k,
        (bothPasses k .left u h).2 = Φ (Lib.N8_2Down.upData k u h, (upPass k .left u h).noise)) ∧
      Lib.N8_2Down.RecordNearK k (Lib.N8_2Down.readKernel k Φ))
    (k : ℝ) (hk : ordinary k) (M : Curve) (hm : Middle M)
    (u : Wall) (hu : u.valid) (h : u.top < 0) (b : ℕ → ℝ)
    (hc : ∀ n, 0 < b n ∧ ∀ i, u.pos i < b n) (hb : Filter.Tendsto b Filter.atTop Filter.atTop) :
    u.shieldLimit (fun n => u.changeTop (b n)) k .left M :=
  n8_2_body_check hmeas
    (fun k hk => by
      obtain ⟨Φ, hΦ, hae, hrec⟩ := hread k hk
      exact Lib.N8_2Down.nearTop_of_reading (fun k s u hk hu => n7_3 k s u hk hu) hk
        (hmeas k hk) hΦ hae hrec)
    k hk M hm u hu h b hc hb

/-- The proposed body with the total-variation form of the matched end data (N8_2Split). The open
premises are passes measurability, the a.e. reading `Φ`, measurability of its kernel and
`RecordNearTV`. -/
theorem n8_2_body_check_readingTV
    (hmeas : ∀ k, ordinary k → Lib.N8_2Root.PassesMeasurable k)
    (hread : ∀ k, ordinary k → ∃ Φ : Lib.N8_2Down.UpData × HField → Curve, Measurable Φ ∧
      (∀ u : Wall, u.valid → ∀ᵐ h ∂(passWord k .left u).field k,
        (bothPasses k .left u h).2 = Φ (Lib.N8_2Down.upData k u h, (upPass k .left u h).noise)) ∧
      Measurable (Lib.N8_2Down.readKernel k Φ) ∧
      Lib.N8_2Split.RecordNearTV k (Lib.N8_2Down.readKernel k Φ))
    (k : ℝ) (hk : ordinary k) (M : Curve) (hm : Middle M)
    (u : Wall) (hu : u.valid) (h : u.top < 0) (b : ℕ → ℝ)
    (hc : ∀ n, 0 < b n ∧ ∀ i, u.pos i < b n) (hb : Filter.Tendsto b Filter.atTop Filter.atTop) :
    u.shieldLimit (fun n => u.changeTop (b n)) k .left M :=
  n8_2_body_check hmeas
    (fun k hk => by
      obtain ⟨Φ, hΦ, hae, hKm, hrec⟩ := hread k hk
      exact Lib.N8_2Split.nearTop_of_readingTV (fun k s u hk hu => n7_3 k s u hk hu) hk
        (hmeas k hk) hΦ hae hKm hrec)
    k hk M hm u hu h b hc hb

/-- The same body with `RecordNearTV` and the kernel measurability split into their named inputs:
N1's three word facts (7.3 drafts), the a.e. reading, the TV record match (C1, C2) and the downward
match (C3-C6). -/
theorem n8_2_body_check_matchTV
    (hmeas : ∀ k, ordinary k → Lib.N8_2Root.PassesMeasurable k)
    (hword : ∀ k, ordinary k → (Measurable fun p : Side × Wall => passWord k p.1 p.2) ∧
      (Measurable fun w : Word => w.field k) ∧ ∀ w : Word, IsProbabilityMeasure (w.field k))
    (hread : ∀ k, ordinary k → ∃ Φ : Lib.N8_2Down.UpData × HField → Curve, Measurable Φ ∧
      (∀ u : Wall, u.valid → ∀ᵐ h ∂(passWord k .left u).field k,
        (bothPasses k .left u h).2 = Φ (Lib.N8_2Down.upData k u h, (upPass k .left u h).noise)) ∧
      ∃ Mt : ℝ → Set (Lib.N8_2Down.UpData × Lib.N8_2Down.UpData),
        (∀ ρ, MeasurableSet (Mt ρ)) ∧ Lib.N8_2Match.UpMatchTV k Mt ∧
        Lib.N8_2Split.DownMatch k (Lib.N8_2Down.readKernel k Φ) Mt)
    (k : ℝ) (hk : ordinary k) (M : Curve) (hm : Middle M)
    (u : Wall) (hu : u.valid) (h : u.top < 0) (b : ℕ → ℝ)
    (hc : ∀ n, 0 < b n ∧ ∀ i, u.pos i < b n) (hb : Filter.Tendsto b Filter.atTop Filter.atTop) :
    u.shieldLimit (fun n => u.changeTop (b n)) k .left M :=
  n8_2_body_check hmeas
    (fun k hk => by
      obtain ⟨hPW, hF, hprob⟩ := hword k hk
      obtain ⟨Φ, hΦ, hae, Mt, hMt, hup, hdown⟩ := hread k hk
      exact Lib.N8_2Match.nearTop_of_matchTV (fun k s u hk hu => n7_3 k s u hk hu) hk
        (hmeas k hk) hPW hF hprob hΦ hae hMt hup hdown)
    k hk M hm u hu h b hc hb

#print axioms n8_2_body_check
#print axioms n8_2_body_check_matchTV
#print axioms n8_2_body_check_readingTV
#print axioms n8_2_body_check_meas
#print axioms n8_2_body_check_reading
#print axioms n8_2_body_check_down
#print axioms Lib.N8_2Down.nearTop_of_records
#print axioms Lib.N8_2Down.downArc_eq
#print axioms Lib.N8_2Root.n8_2_of_core
#print axioms Lib.N8_2Root.topCore_of_near
#print axioms Lib.N8_2Root.pocketTop
