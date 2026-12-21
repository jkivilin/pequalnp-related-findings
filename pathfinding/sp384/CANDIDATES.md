# SP384: further reading suggested by the user (2026-12-20 16:10:07 UTC)

The user pasted a list of 19 neighbouring papers with one-line descriptions (source of the list
not stated; the descriptions are the list's, NOT checked by me unless marked). Status column:
J = also cited in the journal version (papers/user-supplied/3778166.txt); A = seen in my arXiv
listing of today; - = not verified at all. None of these is read.

Foundations
- Jerabek, Dual weak pigeonhole principle, Boolean complexity, and derandomization (APAL 2004). [J; CHR abstract]
- Kleinberg, Korten, Mitropolsky, Papadimitriou, Total Functions in the Polynomial Hierarchy (ITCS 2021). [-]
- Kannan 1982; Miltersen, Vinodchandran, Watanabe (COCOON 1999). [J]
- Cai, S_2^p in ZPP^NP (JCSS 2007). [J]
- Korten, Range avoidance and the complexity of explicit constructions (Bull. EATCS 2025), survey. [-]
Barriers
- Aaronson, Wigderson, Algebrization (TOCT 2009). [-]
- Chen, Hu, Ren, New Algebrization Barriers ... Missing-String (ITCS 2026, arXiv 2511.14038). [-]
- Santhanam, Circuit Lower Bounds for Merlin-Arthur Classes (STOC 2007). [J cites San09]
- Ilango, Li, Williams (STOC 2023); Chen, Li (STOC 2024): cryptographic hardness of Avoid. [-]
- Ren, Wang, Zhong, Hardness of Range Avoidance ... from Demi-Bits (arXiv 2511.14061). [A: title matches]
Algorithmic method
- Impagliazzo, Kabanets, Wigderson (JCSS 2002), easy witness lemma. [J cites IKW02 via CHR]
- Kabanets, Impagliazzo (2004), PIT and circuit lower bounds. [named in the abstract of 2611.07972]
Follow-ups 2024-26
- Korten and Pitassi, Strong vs. Weak Range Avoidance and the Linear Ordering Principle (FOCS 2024).
  [J, ref. 40] The pasted list names Korten alone; the journal version's reference has both authors.
- Gajulapalli, Li, Volkovich, Oblivious Complexity Classes Revisited (FSTTCS 2024). [J]
- Chen, Li, Liang, Maximum Circuit Lower Bounds for Exponential-Time Arthur Merlin (STOC 2025). [J]
- Huang, Li, Zhong, Range Avoidance and Remote Point (ITCS 2026). [-]

Claims in the list that would change NOTES if true, to verify from the papers themselves:
(a) Korten(-Pitassi): Li's algorithm settles the Vyas-Williams Missing-String depth-3 question
    positively, and there are black-box barriers against extending CHR/Li to "strong" Avoid.
(b) Chen-Hu-Ren: algebrization barriers for pushing the BFT MA_E bound past half-exponential.
(c) Ilango-Li-Williams, Chen-Li, Ren-Wang-Zhong: conditional hardness of Avoid (what exactly
    is ruled out, under which assumption) - relevant to NOTES Section 3 ("constructive" barriers).
Priority for 384 after the reset: (a), then the survey, then (c), then (b); the rest are background.
