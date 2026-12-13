# Card deck

- Workbench #E4EBFA; face #FFFFFF; pencil #19274A; card stock #233A81; accepted #185847; rejected #902F49. State colors carry words and symbols.
- System sans for controls and card headlines (32/22/16/14 px); monospace only for Lean, code, and receipt. Wrap claims at 56 characters; evidence expands vertically.

```text
Review desk    Case name                         Proof verdict
               Proof and artifact record [open]

[Unsorted]             card with blue spine        [Accepted]
[claim slips]          2 / 3                Flip   [Rejected]
                       Plain sentence
                       Proof / recorded review
                       Note
                       Reject               Accept
                       Previous            Next

Receipt [Export] [Show JSON]
```

- Three piles with count + selectable card slips, not a grid of claim previews. One card, one deep-blue spine. Reverse holds formal evidence, not a modal.
- Recorded decisions go in their own piles; stale decisions return to Unsorted. Sorting moves the card and advances to the next unsorted card. Pile buttons reopen a sorted card; Clear draft restores its original position. Receipt = only session decisions.
- Phone shows the full card first, then the piles. Move focus to the heading on navigation/sorting, retain switch focus on flip. Buttons and Tab/Enter suffice; Arrow keys change cards when the claim heading has focus.
